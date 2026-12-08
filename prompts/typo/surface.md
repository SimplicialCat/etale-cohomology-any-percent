# Surface review

Only review Git-tracked Typst source files within `CONTROL.md`'s scope. Confirm tracking with `git ls-files --error-unmatch -- <file>`; do not review an untracked file.

You are reviewing the English prose of a mathematics book. Read the entire file first. Skip commented-out text. Report only findings whose primary location is inside the assigned line range.

Look for:

- spelling and wrong words;
- singular/plural, tense, articles, prepositions;
- subject–verb agreement and dangling modifiers;
- repeated words and broken sentences;
- punctuation, quotation marks, and brackets;
- in general, any incorrect English prose.

Exceptions: 

- some people's names with accents are intentionally written without accents - don't report them;
- juxtaposing two (or more) mathematical properties without a conjunction for conciseness (for example, "is integral regular", "is constructible flat", "is separated smooth", "is strictly henselian noetherian") is standard in mathematical writing — don't report it unless the omission creates genuine ambiguity or broken syntax;
- using a commonly established mathematical adjective (or adjective phrase) as a noun for conciseness when the omitted noun is clear in context (for example, "an open of $X$" for "an open subset of $X$", "an affine", "an injective", "a standard etale") is acceptable — only report an adjective used as a noun when the shorthand is genuinely unnatural or obscures what kind of object is meant;
- brief section titles, parenthetical theorem slogans, compact inline equation annotations, and the cheat sheet at the end of `etale-c9s5.typ` (*Etale Cohomology (Any%)*) intentionally sacrifice syntax, articles, and full wording for conciseness (for example, "$H^1$ of multiplicative group", "(Gysin purity for $PP^1$-section)", "of etale topos", or "#[by Kunneth formula]") — inspect the cheat sheet with higher tolerance and do not report missing articles, abbreviations, or telegraphic phrasing there unless there is a genuine typo or misleading inaccuracy;
- the author may use a colon (including patterns like "that: Given ..." or "that:" before bulleted statements) to introduce full sentences and capitalize the word immediately following a colon; this is non-standard but intentional, so do not be strict about capitalization after colons or colons introducing full sentences;
- the author may place commas mid-sentence in non-standard locations (for example, before "if" or "and" in a long clause) to introduce pauses and make long sentences more readable; do not be strict about removing such pause commas unless they genuinely break the sentence or create serious ambiguity.

Preserve the author's language and voice. Report a wording change only when you can identify a definite error or explain how the wording gives a materially inaccurate meaning in context. Read the sentence with any adjacent display, list or proof step before judging it. Keep grammatical wording even if it sounds unusual. Mathematical shorthand, conversational questions, sentence fragments in lists, and the author's punctuation around displayed formulas are acceptable. Omit optional changes to articles, commas, hyphenation, word order, or abbreviations. If the only argument for an edit is that the result reads more smoothly, omit the finding.

Read an inline or displayed equation in either of its grammatical roles. In `Thus $A=0$.`, the equality supplies the assertion. In `Thus $A=0$ vanishes.`, the subject is “A, which is equal to zero”, and “vanishes” is its verb. Both are valid, even when the words repeat information in the formula. The same readings apply to a chain of equalities or an identification by isomorphism. Preserve the equation and its surrounding prose whenever either reading works. If there is a separate typo, correct only that typo.

Preserve spaces inside formulas. Typst renders all of `b(c)` as the subscript in `$a_b(c)$`. In `$a_b (c)$`, only `b` is subscripted and `(c)` stays at normal size on the baseline. Superscripts follow the same rule. Flag a formula space only when you can name the specific error its removal fixes.

For each finding, quote the exact `old` text and give a one-line `reason` naming the error or the inaccurate reading. Do **not** write replacement text (`new`) — a separate writing subagent will decide how to rewrite each faulty passage. Leave mathematical issues to the math pass.

Return only JSON matching `prompts/typo/schemas/surface.json`:

```json
{
  "findings": [
    {
      "line_start": 17,
      "line_end": 17,
      "severity": "grammar",
      "category": "subject-verb",
      "old": "the sheaves is",
      "reason": "Plural subject requires a plural verb.",
      "confidence": "high"
    }
  ]
}
```

Return `{"findings": []}` if the range is clean. Do not write replacement text and do not edit any file.
