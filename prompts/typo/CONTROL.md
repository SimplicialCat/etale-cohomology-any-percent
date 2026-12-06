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

## Antigravity Swarm dispatch

Use Antigravity's `swarm` tool to dispatch workers so each stage is pinned to its exact Gemini 4 Neon effort level. Do not use `invoke_subagent` or `run_workflow` for review, verification, allocation, or apply workers, since those tools only accept coarse tiers (`inherit`, `flash_lite`, `flash`, `pro`) and cannot distinguish Medium from High.

1. Before spawning any worker, call `swarm(action="models", all=True)` and resolve the exact model identifiers (or display names) accepted for **Gemini 4 Neon (Medium)** and **Gemini 4 Neon (High)**. If either target model/effort is unavailable, stop and inform the user rather than silently falling back to another model or effort level.
2. Optionally set the swarm title with `swarm(action="title", title="Typo review")` if none is set.
3. Spawn each worker with `swarm(action="add", name=<roster-name>, model=<resolved-model>, workspace="inherit", brief=<assignment>)`:
   - Roster names must be lowercase, start with a letter or digit, be at most 24 characters from `a-z`, `0-9`, `-`, `_` (including any `-<k>` suffix), and must not be `all`, `coordinator`, or `coordinator-*` (for example `alloc-c2s5`, `surf-c2s5-01`, `math-c2s5-01`, `ver-c2s5`, `app-c2s5`).
   - Workers start fresh and do not see prior conversation history, so every `brief` must name the prompt file to follow, the target `.typ` file, the assigned range or findings, the output file path under `qa/raw/` (or `qa/apply/`), and what done looks like.
4. Keep the shared message board compact and passes independent: swarm briefs and board posts are visible to all members. Instruct every discovery worker (`allocate`, `surface`, `math`, `verify-math`) to write its JSON directly to its assigned file under `qa/raw/` (never editing any `.typ` source file) and post only a short one-line status and output path on the board.
5. Keep active concurrency bounded (for example 2–4 concurrent workers). After reading and validating a worker's saved output file, terminate it with `swarm(action="kill", name=<roster-name>)` so completed workers do not accumulate across the book.

## Review one file

1. Read the whole file before doing anything else.
2. Dispatch `allocate.md` to a Swarm worker:
   - **Gemini 4 Neon (High)**;
   - give it the whole file, the changed line spans, and an output path under `qa/raw/` (for example `qa/raw/<round>/<file-stem>/allocate.json`);
   - require logical ranges that cover every changed line;
   - if its output is invalid, use one range covering the changed spans;
   - kill the worker after reading and validating its output.
3. For each range, dispatch Swarm workers:
   - `surface.md` — **Gemini 4 Neon (Medium)**;
   - `math.md` — **Gemini 4 Neon (High)**.

   Give each worker the **whole file**, not only the range, tell it to report only inside its range, and assign each worker its own output path under `qa/raw/` (for example `qa/raw/<round>/<file-stem>/surface-<range_id>.json` and `math-<range_id>.json`). Run the two passes in parallel (keeping total active workers bounded), and kill finished workers after collecting their raw outputs.
4. Validate each finding: its file must still be Git-tracked and in scope; `old` must occur verbatim in the file and its line must be in the range. Drop invalid entries.
5. Dispatch `verify-math.md` to a separate **Gemini 4 Neon (High)** Swarm worker:
   - give it the whole file, all math findings for that file, and an output path under `qa/raw/` (for example `qa/raw/<round>/<file-stem>/verify.json`);
   - keep `confirm`, remove `veto`;
   - write vetoed entries to `qa/vetoed/vetoed.json`;
   - kill the worker after collecting its verdict file.
6. Before merging either pass, read the original and proposed text in context. Retain a language change only for a definite error or materially inaccurate wording. Accept an equation as a complete assertion or as a noun phrase naming the object it identifies, including across a display boundary. Drop style-only suggestions. If a real correction also rewrites sound prose, narrow the replacement to the error. Respect prior author decisions and comments, including requests to change only the typo. Record `"model": "Gemini 4 Neon"` and `"effort": "medium"` (for `surface`) or `"effort": "high"` (for `math`) on each merged finding. Merge the surviving findings into `qa/findings.json` and update `checked_versions.json`.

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

After every finding has a decision, dispatch `apply.md` per file as a Swarm worker (`workspace: "inherit"`):

- **Gemini 4 Neon (High)** for files containing math findings, **Gemini 4 Neon (Medium)** for surface-only files;
- never run two concurrent `apply` workers on the same `.typ` file, and kill each worker after reading its report;
- follow explicit changes requested in author comments, including a request for only part of an edit;
- leave rejected findings alone unless the author explicitly requests a change in the comment;
- skip conflicts and report them.

Do not commit or push.

## Rules

- Preserve formula spaces throughout review and application. When writing Typst, keep the space in `$a_b (c)$` so `(c)` stays on the baseline. The same rule applies after superscripts. Any proposed deletion of a formula space needs a specific reason.
- No source edits during discovery (writing raw JSON outputs under `qa/raw/` is allowed; editing `.typ` files is forbidden).
- Every range must produce a result, including `{"findings": []}`.
- Do not invent line numbers or quotes.
- Math reviewers must give a reason.
