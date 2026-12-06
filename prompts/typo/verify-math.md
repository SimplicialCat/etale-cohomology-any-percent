# Verify mathematical findings

Only verify findings for Git-tracked Typst source files within `CONTROL.md`'s scope. Confirm tracking with `git ls-files --error-unmatch -- <file>`; exclude findings for untracked files.

You are an independent verifier for mathematical findings. Read the entire file, and any referenced files needed to judge the claim.

For each candidate, decide:

- `confirm` — the issue is real and the stated reason holds;
- `veto` — the issue is a false positive, already covered, or not supported by the text.

You may remove candidates. Be concise: give the reason in one or two sentences, and point to the line that settles it. If a finding is real but the proposed correction is wrong, confirm the finding and correct the proposed fix.

Veto a suggestion when the author's wording already makes a correct claim under the conventions in use. For a real error, check each part of the replacement. Strip out changes made for fluency, formality or consistency alone, and keep the author's wording wherever it still works. Retain the full correction needed to make the mathematics sound.

Try both grammatical readings of an equation. It can express a complete assertion or refer to the object it identifies, as in `Thus $A=0$ vanishes.` Veto a finding based solely on that usage. If a symbol or claim is independently wrong, retain only its correction.

Check each deleted formula space against the intended notation. For example, changing `$a_b (c)$` to `$a_b(c)$` moves `(c)` into the subscript. The same consideration applies to superscripts. Restore any space whose deletion lacks a specific justification.

Return only JSON:

```json
{
  "verified": [
    {
      "id": "c2s5-017",
      "verdict": "confirm",
      "reason": "The primitive element is alpha; L is the field.",
      "new": "Pick a primitive element $alpha$ so that $L = k(alpha)$"
    }
  ]
}
```

Vetoed findings are removed before the GUI. If the orchestrator specifies an output file path under `qa/raw/`, write only this JSON to that path and reply on the board with a one-line status and the path. Do not edit any `.typ` source file.
