module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhua Sun, Hui Li, Zilong Wang, Tongjiang
   Yan, "$p$-ary sequences with six-valued cross-correlation function: a new decimation of Niho
   type", arXiv:1105.2783 (v1), https://arxiv.org/abs/1105.2783. Original paper copyright (c)
   2011 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1105_2783.Example1Orbits

/-!
# Orbit-Chunk Residue-Difference Verification (Chunks 5–7) for Example 1

Kernel verification of `checkOrbitList` on `orbitChunk5`, `orbitChunk6`, and `orbitChunk7` for
Example 1 (`main.tex:347-359`).

## Source correspondence

- `main.tex`, Example 1 (`lines 347–359`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1105_2783

/-- Verification of orbit chunk 5. -/
lemma checkOrbitChunk5_ok :
    checkOrbitList orbitChunk5 = (true, (30, 26, 30, 6, 0, 0)) := rfl

/-- Verification of orbit chunk 6. -/
lemma checkOrbitChunk6_ok :
    checkOrbitList orbitChunk6 = (true, (42, 39, 6, 0, 0, 3)) := rfl

/-- Verification of orbit chunk 7. -/
lemma checkOrbitChunk7_ok :
    checkOrbitList orbitChunk7 = (true, (24, 39, 24, 0, 0, 0)) := rfl

end Papers.arxiv_1105_2783
