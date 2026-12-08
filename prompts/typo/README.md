# Typo review prompts

This directory contains the review protocol for the English source. The goal is to find typos, English errors, and mathematical errors without editing the source during review.

Preserve the author's voice. Flag language only when it is clearly incorrect or materially misstates the intended meaning. A correction should leave sound wording intact, including when it accompanies a mathematical fix. Juxtaposed mathematical properties without a conjunction (e.g. "is integral regular"), commonly established mathematical adjectives used as nouns (e.g. "an open of $X$", "a standard etale"), and concise section titles, brief theorem slogans, or compact equation/cheat-sheet annotations sacrificing syntax or articles for conciseness are intentional shorthand; flag them only when genuinely unnatural, typoed, or ambiguous. Likewise, the author may use a colon (including patterns such as "that:" or before displays/lists) to introduce full sentences or capitalize the word following a colon, and may place commas mid-sentence in non-standard locations (such as before "if" or "and") to introduce breathing pauses in long sentences for readability; these are intentional, so do not be strict about capitalization/colons or mid-sentence pause commas. Inspect the cheat sheet at the end of `etale-c9s5.typ` (*Etale Cohomology (Any%)*) with higher tolerance in both surface and math review: do not flag routine technical hypotheses or syntax dropped for compactness unless there is a clear typo, wrong formula, or flatly misleading definition. When rewriting or inserting passages, match the book's wording/punctuation style, prefer splitting sentences with periods over using semicolons, split long explanations into well-paced paragraphs, and balance prose with inline and block formulas (using display blocks to give gentle emphasis and avoid intimidating walls of dense prose).

An inline or displayed equation can supply a sentence's verb or stand for the object it identifies. Both `Thus $A=0$.` and `Thus $A=0$ vanishes.` are intentional. In the second sentence, read the subject as “A, which is equal to zero”.

Preserve the author's spaces inside formulas. Remove a space only when you can explain the specific error its removal fixes. In Typst, `$a_b(c)$` puts all of `b(c)` in the subscript. Write `$a_b (c)$` to put only `b` in the subscript and keep `(c)` at normal size on the baseline. Apply the same rule when writing superscripts, as in `$f^2 (x)$`.

## Scope

Only Git-tracked Typst chapter sources are eligible. Enumerate them with `git ls-files -z -- 'etale-c*.typ'`, and review their current working-tree contents. Do not use a filesystem glob as the review list. Untracked files, including ignored `*-defunct*.typ` copies, must not be reviewed or retained in QA findings or state. `CONTROL.md` defines the corresponding cleanup and eligibility checks.

## Files

- `allocate.md` — partition a file into logical review ranges (read-only).
- `surface.md` — find spelling, grammar, and punctuation errors with reasons (read-only; no replacement text).
- `math.md` — find mathematical errors, both minor and serious, with reasons (read-only; no replacement text).
- `verify-math.md` — independent read-only check of math findings and drafted math replacements.
- `draft.md` — decide how to replace each faulty passage and write `new` (without editing `.typ` files).
- `apply.md` — apply reviewed decisions after the author has seen every finding.
- `schemas/` — strict JSON Schemas passed to `codex exec --output-schema`.
- `CONTROL.md` — the orchestrator's control flow.
- `START.md` — one-line entry point for a complete review.

## Tools

- `tools/qa_gui.py` — local review UI.
- `tools/qa_render.py` — Typst before/after crops using `locate()`.

## Start

Run in Antigravity with either:

> Read `prompts/typo/START.md` and follow it.

or explicitly in Swarm mode (to open the Swarm UI directly):

> `/swarm` Read `prompts/typo/START.md` and follow it.

`START.md` loads the workspace skill `.agents/skills/typo-review/SKILL.md` (which authorizes Antigravity's `swarm` tool for Gemini writing workers and routes all GPT reading/verification calls through `codex` on the command line) and sends the orchestrator to `CONTROL.md`, which owns the review flow.

## Models

Antigravity is the orchestrator harness, with a strict reading/writing split:

- **Reading, finding, attaching reasons, and verification** (`allocate`, `surface`, `math`, `verify-math`): **GPT 6.2 Astra (High)** invoked exclusively via the `codex` CLI (`codex exec -m gpt-6.2-astra -c 'model_reasoning_effort="high"' -s read-only --ephemeral`). Never dispatch GPT models via Antigravity's own GPT subagent or Swarm model feature.
- **Writing replacements and applying edits** (`draft`, `apply`): **Gemini 4 Neon (High)** invoked via Antigravity Swarm (`swarm` tool — not `invoke_subagent` or `run_workflow`, which only support coarse model tiers).

## Review flow

1. `allocate` (GPT 6.2 Astra, High via `codex`) reads the whole file and returns logical line ranges.
2. `surface` and `math` (GPT 6.2 Astra, High via `codex`) each read the **whole file**, report errors only inside their assigned range, and output `old` + `reason` without writing replacement prose.
3. `verify-math` Mode 1 (GPT 6.2 Astra, High via `codex`) reads the whole file and confirms or vetoes each math candidate.
4. `draft` (Gemini 4 Neon, High via Antigravity Swarm) reads the whole file and all surviving findings, decides how to replace each faulty passage, and writes `new` without editing source files.
5. `verify-math` Mode 2 (GPT 6.2 Astra, High via `codex`) verifies each drafted math replacement (`confirm`, `revise` with reason, or `veto`); any `revise` item is sent back to Gemini `draft` to rewrite `new`.
6. The author reviews every surviving finding in the GUI.
7. `apply` (Gemini 4 Neon, High via Antigravity Swarm) applies accepted changes and comments.

## Review UI

```bash
python3 tools/qa_gui.py --findings qa/findings.json --decisions qa/decisions.json
```

`F` accepts, `J` rejects. Findings can be filtered and sorted by pass or severity. Rendered `old` / `new` crops are served from `qa/renders/` when the runner was called with `--render`.

Do not edit source files during steps 1–6. Do not run a separate mechanical spellcheck pass; these prompts are the review.

## Finding format

```json
{
  "id": "c2s5-017",
  "pass": "math",
  "file": "etale-c2s5.typ",
  "range_id": "c2s5-02",
  "line_start": 322,
  "line_end": 324,
  "severity": "serious-math",
  "category": "wrong-object",
  "old": "Pick a primitive element $L = k(alpha)$",
  "new": "Pick a primitive element $alpha$ so that $L = k(alpha)$",
  "reason": "The primitive element is alpha, not the field L.",
  "confidence": "high",
  "model": "GPT 6.2 Astra",
  "effort": "high",
  "writer_model": "Gemini 4 Neon",
  "writer_effort": "high"
}
```

`old` must occur verbatim in the file. Every finding needs a concise reason.
