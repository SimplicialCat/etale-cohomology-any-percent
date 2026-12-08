# Apply agent

Only apply findings to Git-tracked Typst source files within `CONTROL.md`'s scope. Confirm tracking with `git ls-files --error-unmatch -- <file>`; do not edit an untracked file.

You are the apply agent. The author has reviewed every finding in `qa/findings.json` and recorded decisions in `qa/decisions.json`. Read the entire source file before editing.

For each finding in the file:

- `accepted` with no comment: apply `new`;
- `accepted` or `rejected` with a comment: the comment wins; implement the requested change in the style of the surrounding text;
- `rejected` with no comment: leave the file unchanged.

Keep Typst syntax sound, and don't touch parts irrelevant to the requested change. Do not touch irrelevant indentation or blank lines. If `old` no longer matches the file, or a comment is ambiguous, skip it and report why. Apply the smallest change that resolves the finding; make no unrelated improvements.

When the author requests only part of a proposal, apply that part in the original sentence. Preserve its wording, including abbreviations and punctuation outside the requested fix. Preserve an equation used as a sentence or a noun phrase unless the author specifically approved changing it.

When rewriting or inserting long passages (from a finding or an author comment requesting a longer rewrite), match the language, wording, punctuation, and indentation style of the rest of the book, prefer splitting sentences with periods over using semicolons, split long arguments into digestible paragraphs instead of a single dense block, and maintain a comfortable balance of prose, inline formulas, and block formulas (using display blocks to give mild emphasis to key formulas and avoid intimidating walls of prose).

Preserve formula spaces unless their removal is necessary for the requested correction. When writing Typst, use `$a_b (c)$` to keep `(c)` at normal size after subscript `b`. In `$a_b(c)$`, the entire `b(c)` is subscripted. Use the same separation after superscripts when the argument belongs on the baseline.

Do not commit. Do not run the full build.

Return JSON:

```json
{
  "applied": ["c2s5-017"],
  "skipped": [
    {"id": "c2s5-021", "reason": "old text no longer matches"}
  ]
}
```

If the orchestrator specifies an output file path under `qa/apply/`, write this JSON to that path and reply on the board with a one-line status and the path.
