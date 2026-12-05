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
# Orbit-Chunk Residue-Difference Verification (Chunks 2–4) for Example 1

Kernel verification of `checkOrbitList` on `orbitChunk2`, `orbitChunk3`, and `orbitChunk4` for
Example 1 (`main.tex:347-359`).

## Source correspondence

- `main.tex`, Example 1 (`lines 347–359`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1105_2783

/-- Verification of orbit chunk 2. -/
lemma checkOrbitChunk2_ok :
    checkOrbitList orbitChunk2 = (true, (54, 36, 0, 3, 0, 0)) := rfl

/-- Verification of orbit chunk 3. -/
lemma checkOrbitChunk3_ok :
    checkOrbitList orbitChunk3 = (true, (12, 48, 18, 6, 2, 6)) := rfl

/-- Verification of orbit chunk 4. -/
lemma checkOrbitChunk4_ok :
    checkOrbitList orbitChunk4 = (true, (30, 39, 18, 3, 0, 0)) := rfl

end Papers.arxiv_1105_2783
