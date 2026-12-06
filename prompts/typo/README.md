# Typo review prompts

This directory contains the review protocol for the English source. The goal is to find typos, English errors, and mathematical errors without editing the source during review.

Preserve the author's voice. Flag language only when it is clearly incorrect or materially misstates the intended meaning. A correction should leave sound wording intact, including when it accompanies a mathematical fix.

An inline or displayed equation can supply a sentence's verb or stand for the object it identifies. Both `Thus $A=0$.` and `Thus $A=0$ vanishes.` are intentional. In the second sentence, read the subject as “A, which is equal to zero”.

Preserve the author's spaces inside formulas. Remove a space only when you can explain the specific error its removal fixes. In Typst, `$a_b(c)$` puts all of `b(c)` in the subscript. Write `$a_b (c)$` to put only `b` in the subscript and keep `(c)` at normal size on the baseline. Apply the same rule when writing superscripts, as in `$f^2 (x)$`.

## Scope

Only Git-tracked Typst chapter sources are eligible. Enumerate them with `git ls-files -z -- 'etale-c*.typ'`, and review their current working-tree contents. Do not use a filesystem glob as the review list. Untracked files, including ignored `*-defunct*.typ` copies, must not be reviewed or retained in QA findings or state. `CONTROL.md` defines the corresponding cleanup and eligibility checks.

## Files

- `allocate.md` — partition a file into logical review ranges.
- `surface.md` — spelling, grammar, punctuation.
- `math.md` — mathematical errors, both minor and serious.
- `verify-math.md` — independent check of math findings; may veto false positives.
- `apply.md` — apply reviewed decisions after the author has seen every finding.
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

`START.md` loads the workspace skill `.agents/skills/typo-review/SKILL.md` (which authorizes Antigravity's `swarm` tool for exact per-worker model pinning) and sends the orchestrator to `CONTROL.md`, which owns the review flow.

## Models

Use Antigravity Swarm workers (`swarm` tool — not `invoke_subagent` or `run_workflow`, which only support coarse model tiers) with Gemini 4 Neon models:

- `allocate`, `math`, `verify-math`: **Gemini 4 Neon (High)**
- `surface`: **Gemini 4 Neon (Medium)**
- `apply`: **Gemini 4 Neon (Medium)** for surface-only changes; **Gemini 4 Neon (High)** if any math is involved

## Review flow

1. `allocate` reads the whole file and returns logical line ranges.
2. `surface` and `math` each read the **whole file**, but report only inside their assigned range.
3. `verify-math` reads the whole file, confirms or vetoes each math candidate.
4. The author reviews every surviving finding in the GUI.
5. `apply` applies accepted changes and comments.

## Review UI

```bash
python3 tools/qa_gui.py --findings qa/findings.json --decisions qa/decisions.json
```

`F` accepts, `J` rejects. Findings can be filtered and sorted by pass or severity. Rendered `old` / `new` crops are served from `qa/renders/` when the runner was called with `--render`.

Do not edit source files during steps 1–4. Do not run a separate mechanical spellcheck pass; these prompts are the review.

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
  "model": "Gemini 4 Neon",
  "effort": "high"
}
```

`old` must occur verbatim in the file. Every finding needs a concise reason.
