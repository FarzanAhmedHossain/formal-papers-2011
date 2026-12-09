/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Martinez-Ranero, "Well-quasi-ordering
   Aronszajn lines", Fund. Math. 213 (2011), 197-211, DOI:
   https://doi.org/10.4064/fm213-3-1. Original paper copyright (c) the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/


public import PaperLib.Order.WellQuasiOrder.BetterQuasiOrder.Ramsey

/-!
# Two bqo lemmas replacing [MR]'s uses of the Galvin–Prikry theorem

[MR]'s proof of Theorem 4.8 partitions `[ω]^ω` into three Borel pieces and applies the
Galvin–Prikry theorem twice: once to split a level `𝒜^α` into `{≡ D^+_α}`, `{≡ D^-_α}` and the
rest, and once to compare ranks in `⋃_{ξ<α} 𝒜^ξ`. With PaperLib's definition of bqo (every
locally constant map `[ℕ]^ω → Q` is good for the shift; `PaperLib.Order.BQO.IsBQO`) both uses
are replaced by plain lemmas whose only Ramsey-theoretic input is the clopen Ramsey theorem
(`PaperLib.Order.BQO.finite_ramsey`, Nash-Williams):

* the first use becomes `PaperLib.Order.BQO.IsBQO.sum` (disjoint sums of bqos are bqo)
  together with `PaperLib.Order.BQO.isBQO_of_finite`; see `LevelBQO.lean`;
* the second use is the **rank lemma** `isBQO_of_rank`: if `ρ : X → O` maps into a well-order,
  `ρ x < ρ y` implies `x ≤ y`, and every fibre of `ρ` is bqo, then `X` is bqo.

The auxiliary lemma `locConst_eq_of_shift` (a locally constant map that is invariant under the
shift is constant) replaces [MR]'s "by going to an infinite subset `X'` of `X` we can assume
that `rank(f(Y))` is constant".

## Main declarations

All names are in the namespace `Papers.martinez_ranero_wqo_aronszajn_lines_2011`.

- `locConst_eq_of_shift`: shift-invariant locally constant maps are constant.
- `isBQO_of_isEmpty`, `isBQO_of_rank`: the rank lemma.

## References

- C. Martinez-Ranero, *Well-quasi-ordering Aronszajn lines*, Fund. Math. 213 (2011), 197–211,
  DOI: 10.4064/fm213-3-1, proof of Theorem 4.8.
- S. G. Simpson, *BQO theory and Fraïssé's conjecture*, in R. Mansfield, G. Weitkamp,
  *Recursive aspects of descriptive set theory*, Oxford Univ. Press, 1985, Chapter 9.
-/

public section

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011

open PaperLib.Order.BQO

/-- `shift^[k] X` drops the first `k` elements. -/
theorem shift_iterate_apply (k : ℕ) (X : InfSeq) (i : ℕ) : (shift^[k] X) i = X (i + k) := by
  induction k generalizing X with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, shift_apply]
    congr 1

/-- Gluing: the first `n` elements of `X` followed by a tail of `Y`. -/
private def glueSeq (X Y : InfSeq) (n : ℕ) : InfSeq :=
  OrderEmbedding.ofStrictMono (fun i ↦ if i < n then X i else Y (i - n + X n)) <| by
    intro i j hij
    simp only
    by_cases hj : j < n
    · simp only [hij.trans hj, hj, ↓reduceIte]
      exact X.strictMono hij
    · simp only [hj, ↓reduceIte]
      by_cases hi : i < n
      · simp only [hi, ↓reduceIte]
        calc X i < X n := X.strictMono hi
          _ ≤ Y (X n) := Y.strictMono.id_le _
          _ ≤ Y (j - n + X n) := Y.monotone (by omega)
      · simp only [hi, ↓reduceIte]
        exact Y.strictMono (by omega)

/-- **A shift-invariant locally constant map is constant.** -/
theorem locConst_eq_of_shift {β : Sort*} {g : InfSeq → β} (hg : LocConst g)
    (hs : ∀ X, g (shift X) = g X) (X Y : InfSeq) : g X = g Y := by
  have hit : ∀ k Z, g (shift^[k] Z) = g Z := by
    intro k
    induction k with
    | zero => intro Z; rfl
    | succ k ih => intro Z; rw [Function.iterate_succ_apply', hs, ih]
  obtain ⟨n, hn⟩ := hg X
  let Z := glueSeq X Y n
  have h1 : g Z = g X := hn Z fun i hi ↦ by
    change (if i < n then X i else Y (i - n + X n)) = X i
    simp only [hi, ↓reduceIte]
  have h2 : shift^[n] Z = shift^[X n] Y := by
    ext i
    rw [shift_iterate_apply, shift_iterate_apply]
    change (if i + n < n then X (i + n) else Y (i + n - n + X n)) = Y (i + X n)
    simp only [show ¬ i + n < n by omega, ↓reduceIte]
    congr 1
    omega
  rw [← h1, ← hit n Z, h2, hit]

/-- The empty type is bqo for every relation. -/
theorem isBQO_of_isEmpty {X : Type*} [IsEmpty X] (r : X → X → Prop) : IsBQO r :=
  fun f _ ↦ isEmptyElim (f (RelEmbedding.refl _))

/-- **Rank lemma** (replaces the second use of Galvin–Prikry in [MR] Thm 4.8): let `ρ : X → O`
map into a well-order, such that `ρ x < ρ y` implies `r x y` and the restriction of `r` to each
fibre of `ρ` is bqo. Then `r` is bqo. -/
theorem isBQO_of_rank {X : Type*} {r : X → X → Prop} {O : Type*} [LinearOrder O]
    [WellFoundedLT O] (ρ : X → O) (hlt : ∀ x y, ρ x < ρ y → r x y)
    (hfib : ∀ o : O, IsBQO (fun x y : {x // ρ x = o} ↦ r x.1 y.1)) : IsBQO r := by
  intro f hf
  have hc : LocConst (fun X ↦ compare (ρ (f X)) (ρ (f (shift X)))) :=
    (hf.prod hf.shift).comp (fun p : X × X ↦ compare (ρ p.1) (ρ p.2))
  obtain ⟨w, b, hb⟩ := finite_ramsey _ hc
  have hb' : ∀ Y : InfSeq, compare (ρ (f (Y.trans w))) (ρ (f ((shift Y).trans w))) = b :=
    fun Y ↦ hb Y
  cases b with
  | lt =>
    refine ⟨(RelEmbedding.refl _).trans w, hlt _ _ ?_⟩
    exact compare_lt_iff_lt.mp (hb (RelEmbedding.refl _))
  | gt =>
    exfalso
    obtain ⟨Y, hY⟩ := bqo_of_wellFoundedLT O (fun Y ↦ ρ (f (Y.trans w)))
      ((hf.restrict w).comp ρ)
    exact absurd hY (not_le.mpr (compare_gt_iff_gt.mp (hb' Y)))
  | eq =>
    let g : InfSeq → O := fun Y ↦ ρ (f (Y.trans w))
    have hg : LocConst g := (hf.restrict w).comp ρ
    have hs : ∀ Y, g (shift Y) = g Y := fun Y ↦ (compare_eq_iff_eq.mp (hb' Y)).symm
    let o := g (RelEmbedding.refl _)
    have hgo : ∀ Y, g Y = o := fun Y ↦ locConst_eq_of_shift hg hs Y _
    let f' : InfSeq → {x // ρ x = o} := fun Y ↦ ⟨f (Y.trans w), hgo Y⟩
    have hf' : LocConst f' := by
      intro Y
      obtain ⟨n, hn⟩ := hf.restrict w Y
      exact ⟨n, fun Z hZ ↦ Subtype.ext (hn Z hZ)⟩
    obtain ⟨Y, hY⟩ := hfib o f' hf'
    exact ⟨Y.trans w, hY⟩

end Papers.martinez_ranero_wqo_aronszajn_lines_2011
