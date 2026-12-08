# Typo review control

You are the orchestrator for a typo review running on Antigravity. Read `.agents/skills/typo-review/SKILL.md` and `prompts/typo/README.md`, then follow this file. Do not edit source files before the apply step.

## Scope

Review only **Git-tracked Typst chapter sources**. Build the review list from the Git index, not a filesystem glob:

```bash
git ls-files -z -- 'etale-c*.typ'
```

Exclude every untracked file, including ignored historical copies such as `*-defunct*.typ`. Git tracking determines eligibility; a matching filename or an existing file is not sufficient. Review the current working-tree contents of the eligible files.

Review active content only. Skip Typst line comments and block comments, including nested blocks, in both passes and when verifying findings.

Before resuming a review, remove out-of-scope entries from findings, checked versions, vetoes, and their associated decisions, raw results, and renders. Preserve in-scope decisions and do not delete source files. Recheck eligibility before dispatching, merging, rendering, or applying findings.

## State

Maintain `qa/checked_versions.json`:

```json
{
  "etale-c1s0.typ": {
    "blob": "<git hash-object output>",
    "checked_commit": "<commit checked>",
    "checked_at": "2026-11-15T12:00:00"
  }
}
```

For each tracked `etale-c*.typ` file selected above:

- if the current blob matches the stored blob, skip it;
- if there is no entry, review the whole file;
- otherwise use `git diff <checked_commit> -- <file>` to get the changed line spans and review only those;
- update the entry after the file is fully reviewed.

## Subagent dispatch (Antigravity harness)

This workflow runs on Antigravity with a strict division between reading and writing:

- **GPT 6.2 Astra (High)** performs all reading, error discovery, reason attachment, and verification (`allocate.md`, `surface.md`, `math.md`, `verify-math.md`) **exclusively via the `codex` CLI** (`run_command`). **Never** dispatch GPT models via Antigravity's own GPT subagent or Swarm model feature.
- **Gemini 4 Neon (High)** performs all replacement drafting and file editing (`draft.md`, `apply.md`) via **Antigravity Swarm** (`swarm` tool). Do not use `invoke_subagent` or `run_workflow` for Gemini workers, since those tools only accept coarse tiers (`inherit`, `flash_lite`, `flash`, `pro`) and cannot pin **Gemini 4 Neon (High)**.

### 1. GPT reading & verification subagents via `codex` CLI

1. Before dispatching any GPT pass, check that `codex` is installed and signed in (`codex login status`). If `codex` is unavailable or fails authentication/quota, stop and report the error to the user — never fall back to Antigravity's built-in GPT models.
2. Run each GPT pass non-interactively in a read-only sandbox with strict JSON schema output:

```bash
mkdir -p qa/raw/<round>/<file-stem>
codex exec \
  -m gpt-6.2-astra \
  -c 'model_reasoning_effort="high"' \
  -s read-only \
  --ephemeral \
  -C "$PWD" \
  --output-schema prompts/typo/schemas/<schema>.json \
  -o qa/raw/<round>/<file-stem>/<out>.json \
  - <<'EOF' > qa/raw/<round>/<file-stem>/<out>.log 2>&1
Read and follow prompts/typo/<prompt>.md.
Target file: <file>
<assigned line range, changed spans, or input JSON file path under qa/raw/>
Perform this task directly without spawning subagents. Return only JSON matching the output schema.
EOF
```

3. Use `NotificationTimeoutSeconds` (for example `600`) on `run_command` and run bounded parallel batches (for example 2–4 concurrent `codex exec` processes, such as running `surface` and `math` for a range in parallel) without polling in a loop.
4. Check that `codex exec` exited with code 0 and produced valid JSON at `-o` before consuming it.

### 2. Gemini writing subagents via Antigravity Swarm

1. Before spawning any Gemini writer, call `swarm(action="models", all=True)` and resolve the exact model identifier (or display name) accepted for **Gemini 4 Neon (High)**. Ignore any GPT models listed there. If **Gemini 4 Neon (High)** is unavailable, stop and inform the user rather than silently downgrading.
2. Optionally set the swarm title with `swarm(action="title", title="Typo review")` if none is set.
3. Spawn each Gemini writer with `swarm(action="add", name=<roster-name>, model=<resolved-gemini-4-neon-high>, workspace="inherit", brief=<assignment>)`:
   - Roster names must be lowercase, start with a letter or digit, be at most 24 characters from `a-z`, `0-9`, `-`, `_` (including any `-<k>` suffix), and must not be `all`, `coordinator`, or `coordinator-*` (for example `draft-c2s5`, `draft-c2s5-r2`, `app-c2s5`).
   - Workers start fresh and do not see prior conversation history, so every `brief` must name the prompt file (`prompts/typo/draft.md` or `prompts/typo/apply.md`), the target `.typ` file, the input JSON path under `qa/raw/` (or `qa/findings.json` and `qa/decisions.json`), the output file path under `qa/raw/` (or `qa/apply/`), and what done looks like.
4. Keep the shared message board compact: swarm briefs and board posts are visible to all members. Instruct each Gemini worker to write its JSON directly to its assigned file under `qa/raw/` (for `draft.md`, never editing any `.typ` source file) or `qa/apply/` (for `apply.md`) and post only a short one-line status and output path on the board.
5. Keep active Gemini worker concurrency bounded (for example 2–4 concurrent workers). After reading and validating a worker's saved output file, terminate it with `swarm(action="kill", name=<roster-name>)` so completed workers do not accumulate across the book.

## Review one file

1. Read the whole file before doing anything else.
2. Dispatch `allocate.md` to **GPT 6.2 Astra (High)** via `codex exec` (`prompts/typo/schemas/allocate.json`):
   - give it the whole file and the changed line spans, writing output to `qa/raw/<round>/<file-stem>/allocate.json`;
   - require logical ranges that cover every changed line;
   - if its output is invalid, use one range covering the changed spans.
3. For each range, dispatch **GPT 6.2 Astra (High)** via `codex exec` in parallel:
   - `surface.md` (`prompts/typo/schemas/surface.json`) → `qa/raw/<round>/<file-stem>/surface-<range_id>.json`;
   - `math.md` (`prompts/typo/schemas/math.json`) → `qa/raw/<round>/<file-stem>/math-<range_id>.json`.

   Instruct each `codex exec` call to read the **whole file**, not only the range, report only inside its range, and output `old` + `reason` without writing replacement text. Keep total concurrent `codex exec` processes bounded.
4. Validate each raw finding: its file must still be Git-tracked and in scope; its target text must be active (not commented out); `old` must occur verbatim in the file and its line must be in the range. Assign stable finding IDs and drop invalid entries.
5. Pre-draft math verification — dispatch `verify-math.md` (**Mode 1: Finding verification**) to a separate **GPT 6.2 Astra (High)** via `codex exec` (`prompts/typo/schemas/verify-math-findings.json`):
   - save all validated math findings for that file under `qa/raw/<round>/<file-stem>/math-candidates.json` and pass that path along with the target file;
   - write verdicts to `qa/raw/<round>/<file-stem>/verify-findings.json`;
   - keep `confirm` (retaining any sharpened `reason` from the verifier), remove `veto`;
   - write vetoed entries to `qa/vetoed/vetoed.json`.
6. Draft replacements — save all surviving `surface` findings and confirmed `math` findings for that file to `qa/raw/<round>/<file-stem>/to-draft.json`, and dispatch `draft.md` to a **Gemini 4 Neon (High)** Antigravity Swarm worker:
   - give it the whole `.typ` file, `to-draft.json`, and the output path `qa/raw/<round>/<file-stem>/draft.json`;
   - validate that every drafted entry keeps an `old` occurring verbatim in active text within its range (no `.typ` source edits are allowed in this step);
   - kill the Swarm worker after validating `draft.json`.
7. Post-draft math replacement verification — if the file has any confirmed math findings, save the drafted math entries (`id`, `line_start`, `line_end`, `old`, `new`, `reason`) to `qa/raw/<round>/<file-stem>/math-drafts.json` and dispatch `verify-math.md` (**Mode 2: Replacement verification**) to **GPT 6.2 Astra (High)** via `codex exec` (`prompts/typo/schemas/verify-math-drafts.json`):
   - write verdicts to `qa/raw/<round>/<file-stem>/verify-drafts.json`;
   - keep `confirm`; remove `veto` (writing newly vetoed entries to `qa/vetoed/vetoed.json`);
   - for any `revise` entry (GPT never writes replacement text itself), dispatch one revision pass of `draft.md` to a **Gemini 4 Neon (High)** Swarm worker with the previous draft and GPT's critique in `reason`, writing to `qa/raw/<round>/<file-stem>/draft-rev.json`, then kill the worker and optionally re-check revised math items via Mode 2 (cap at one revision round; if a structural issue still cannot be fixed cleanly, leave `new` empty and keep the critique in `reason` for the author in the GUI).
8. Before merging either pass, read the original and proposed text in context. Retain a language change only for a definite error or materially inaccurate wording. Accept an equation as a complete assertion or as a noun phrase naming the object it identifies, including across a display boundary. Accept juxtaposed mathematical properties without a conjunction (such as "is integral regular" or "is constructible flat"), commonly established substantivized mathematical adjectives whose omitted noun is clear in context (such as "an open of $X$" or "a standard etale"), and concise section titles, brief theorem slogans, or compact display/cheat-sheet annotations that omit articles or syntax for conciseness; retain adjective-as-noun findings only when the usage is genuinely unnatural or ambiguous. Accept the author's non-standard use of colons (including "that:") to introduce full sentences and capitalization immediately following a colon, as well as non-standard mid-sentence commas used as readability pauses in long sentences (e.g. before "if" or "and"); do not be strict on colon/capitalization interactions or pause commas. Inspect the cheat sheet at the end of `etale-c9s5.typ` (*Etale Cohomology (Any%)*) with higher tolerance in both passes: drop findings there that only object to omitted routine hypotheses (e.g. qcqs, noetherianity, connectedness, separated/finite-type, or invertibility of torsion orders) or space-saving shorthand, keeping only clear typos, wrong formulas, or flatly misleading definitions. Drop style-only suggestions. If a real correction also rewrites sound prose, narrow the replacement to the error. When a finding rewrites or inserts a long passage, check that it matches the book's wording/punctuation/indentation style, prefers splitting sentences with periods over chaining clauses with semicolons, splits long arguments into readable paragraphs, and balances prose with inline and block formulas rather than producing a dense wall of text. Respect prior author decisions and comments, including requests to change only the typo. Record `"model": "GPT 6.2 Astra"`, `"effort": "high"`, `"writer_model": "Gemini 4 Neon"`, and `"writer_effort": "high"` on each merged finding. Merge the surviving findings into `qa/findings.json` and update `checked_versions.json`.

## Render

After writing findings:

```bash
python3 tools/qa_render.py --findings qa/findings.json
```

This compiles original and patched section previews, locates the target with Typst `locate()`, and writes `qa/renders/<id>-old.png` / `-new.png`.

## Review

Start the GUI as a background daemon (`run_command` with `IsDaemon: true` so the local server stays running after your turn ends):

```bash
python3 tools/qa_gui.py --findings qa/findings.json --decisions qa/decisions.json
```

Report the URL to the author. Do not accept or reject findings on the author's behalf. The author uses **F** to accept and **J** to reject, and may leave comments.

The source diff shows complete affected lines with five surrounding lines on each side and line numbers. The author can expand the context to 10 or 20 lines per side, or the whole file.

## Apply

After every finding has a decision, dispatch `apply.md` per file as a **Gemini 4 Neon (High)** Antigravity Swarm worker (`workspace: "inherit"`):

- use **Gemini 4 Neon (High)** for every file (both surface-only and math files);
- never run two concurrent `apply` workers on the same `.typ` file, and kill each worker after reading its report;
- follow explicit changes requested in author comments, including a request for only part of an edit;
- leave rejected findings alone unless the author explicitly requests a change in the comment;
- skip conflicts and report them.

Do not commit or push.

## Rules

- Preserve formula spaces throughout review, drafting, and application. When writing Typst, keep the space in `$a_b (c)$` so `(c)` stays on the baseline. The same rule applies after superscripts. Any proposed deletion of a formula space needs a specific reason.
- Strictly separate reading from writing: GPT 6.2 Astra (High) via `codex exec -s read-only` only reads, finds defects, attaches reasons, and verifies; Gemini 4 Neon (High) via Antigravity Swarm writes all replacements (`draft.md`) and applies all edits (`apply.md`).
- Never invoke GPT models through Antigravity's own GPT subagent or Swarm model feature; always call `codex` on the command line.
- No source edits during discovery, verification, or drafting (writing raw JSON outputs under `qa/raw/` is allowed; editing `.typ` files is forbidden until `apply`).
- Every range must produce a result, including `{"findings": []}`.
- Do not invent line numbers or quotes.
- Math reviewers must give a reason.
