# Mathematical review

Only review Git-tracked Typst source files within `CONTROL.md`'s scope. Confirm tracking with `git ls-files --error-unmatch -- <file>`; do not review an untracked file.

Read the entire file before judging anything. Skip commented-out text. You may also read other files in the repository when a cited result or definition matters. Report only findings whose primary location is inside the assigned line range.

Look for:

- wrong quantifiers, implication directions, or equivalence claims;
- wrong objects, arrows, indices, signs, or dimensions;
- missing hypotheses;
- statements that are false as written;
- proof steps that do not follow, circular arguments, or unused assumptions;
- citations whose hypotheses do not match the use;
- notation that changes meaning between nearby lines;
- in general, any unsound mathematical statement.

Classify each finding as `minor-math` or `serious-math`. A reason is required. For a serious error, explain exactly where the statement or proof fails; a counterexample is welcome but not required. If the issue is only a matter of taste or exposition, do not report it.

For each finding, `old` must be exact text from the file. Do **not** write replacement text (`new`) — a separate writing subagent will decide how to rewrite the faulty passage. Instead, make `reason` clear and self-contained: explain exactly what is mathematically wrong, and state the mathematical condition, missing hypothesis, or structural issue that any valid correction must address.

Check what the author actually claims in context, including established notation and standing hypotheses. Keep shorthand that conveys the correct mathematics. A more explicit derivation or a more formal restatement of a valid argument is optional.

Exception — cheat sheet (`etale-c9s5.typ`, *Etale Cohomology (Any%)*): inspect the cheat sheet at the end of `etale-c9s5.typ` with higher tolerance. It intentionally compresses theorems into a compact reference page and drops routine technical hypotheses (such as qcqs, noetherianity, separated/finite-type, connectedness, or invertibility of torsion orders) for space. Do not report omitted standard hypotheses or abbreviated phrasing there unless there is a clear typo, a genuinely wrong formula/direction, or a flatly misleading definition.

An equation can assert an equality or name the object identified by that equality. Read `Thus $A=0$ vanishes.` as “Thus A, which is zero, vanishes.” Use the same convention for displayed formulas and identifications by isomorphism. Check the identification itself and the claim about the object under that reading.

Respect Typst formula spacing. When writing Typst, `$a_b (c)$` puts only `b` in the subscript and keeps `(c)` at normal size on the baseline; in `$a_b(c)$`, the subscript is `b(c)`. The same rule applies to superscripts. Do not report intentional formula spacing as a mathematical error unless you can name the specific mathematical misparsing it causes.

Return only JSON matching `prompts/typo/schemas/math.json`:

```json
{
  "findings": [
    {
      "line_start": 322,
      "line_end": 324,
      "severity": "serious-math",
      "category": "wrong-object",
      "old": "Pick a primitive element $L = k(alpha)$",
      "reason": "The primitive element is alpha, not the field L that it generates; the sentence should introduce alpha as a primitive element generating L = k(alpha).",
      "confidence": "high"
    }
  ]
}
```

Return `{"findings": []}` if the range is clean. Do not write replacement text and do not edit any file.
