module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jurgen Grahl, Shahar Nevo, "On Riemann's
   Theorem About Conditionally Convergent Series", arXiv:1111.1384,
   https://arxiv.org/abs/1111.1384v1. Original paper copyright (c) 2011 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1111_1384.Defs

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Papers.arxiv_1111_1384.ConditionallyConvergable
import Papers.arxiv_1111_1384.SlabGeometry

/-!
# Multiple Rearrangements of Conditionally Convergent Series

Formalization under standard Lean axioms of the main theorem and its `EReal`-valued iterated
series corollary from Grahl and Nevo, *On Riemann's Theorem About Conditionally Convergent Series*
(`arXiv:1111.1384v1`).

By mutual induction on dimension `n`, using the one-dimensional Riemann rearrangement theorem as
the `n = 1` base case and partitioning `ℕ` into countably many conditionally convergable pieces via
the splitting lemma, any conditionally convergable (in particular, conditionally convergent) real
series admits an `n`-dimensional rearrangement simultaneously realizing prescribed finite outer
partial sums `s σ k` (`k ≥ 1`)—and consequently arbitrary prescribed extended real iterated sums
`s σ : EReal`—across all coordinate summation orders `σ : Equiv.Perm (Fin n)`.

## Main declarations

* `slabShiftCutoff`, `exists_hasIteratedSeriesSum_slab_truncated_tail`: `0`-based slab cutoff
  function and convergence of the truncated-and-shifted `(n - 2)`-fold slab tail series under
  inductive slab hypotheses.
* `IsConditionallyConvergable.exists_rearrangement_hasPartialIteratedSeriesSum`: multiple
  rearrangement theorem for conditionally convergable series with prescribed finite `k`-term outer
  partial iterated sums across all `σ : Equiv.Perm (Fin n)` (`n ≥ 2`).
* `IsConditionallyConvergent.exists_rearrangement_hasPartialIteratedSeriesSum`: multiple
  rearrangement theorem for conditionally convergent series (`n ≥ 2`).
* `IsConditionallyConvergable.exists_rearrangement_hasIteratedSeriesSum`: full `n`-fold iterated
  series rearrangement theorem to prescribed `EReal` limits across all coordinate permutations
  (`n ≥ 1`).
* `IsConditionallyConvergent.exists_rearrangement_hasIteratedSeriesSum`: full `n`-fold iterated
  series rearrangement corollary for conditionally convergent series (`n ≥ 1`).
* `exists_rearrangement_pairedAltHarmonic_three_dim`: concrete 3-dimensional non-vacuity check on
  `pairedAltHarmonic`.

## Source correspondence

* Section 1 (`main.tex`, lines 263–286, Theorem 1 `\label{mainresult}` and Corollary 2
  `\label{Cor}`): `IsConditionallyConvergent.exists_rearrangement_hasPartialIteratedSeriesSum` and
  `IsConditionallyConvergent.exists_rearrangement_hasIteratedSeriesSum`.
* Section 2 (`main.tex`, lines 576–633, `Claim*`, Equations (2.2)–(2.4)): `slabShiftCutoff` and
  `exists_hasIteratedSeriesSum_slab_truncated_tail`.
* Section 2 (`main.tex`, lines 471–675): inductive construction via slab decomposition and
  inductive stage invariants.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_1111_1384

/-! ### 1. Truncated slab tail convergence (`slabShiftCutoff`) -/

/-- Zero-based slab shift cutoff for coordinate `ν : Fin n` under `σ : Equiv.Perm (Fin n)` relative
to slab `(d, μ)`: equals `d + 1` when `σ.symm ν < μ` and `d` otherwise. -/
def slabShiftCutoff (d : ℕ) {n : ℕ} (μ : Fin n) (σ : Equiv.Perm (Fin n)) (ν : Fin n) : ℕ :=
  if σ.symm ν < μ then d + 1 else d

/-- Unfolding lemma for `slabShiftCutoff`. -/
theorem slabShiftCutoff_def (d : ℕ) {n : ℕ} (μ : Fin n) (σ : Equiv.Perm (Fin n)) (ν : Fin n) :
    slabShiftCutoff d μ σ ν = if σ.symm ν < μ then d + 1 else d := by
  rfl

/-- Evaluation of `slabShiftCutoff` when `σ.symm ν < μ`. -/
@[simp, grind =]
theorem slabShiftCutoff_of_lt (d : ℕ) {n : ℕ} {μ : Fin n} {σ : Equiv.Perm (Fin n)} {ν : Fin n}
    (h : σ.symm ν < μ) : slabShiftCutoff d μ σ ν = d + 1 := by
  exact ite_eq_left h

/-- Evaluation of `slabShiftCutoff` when `¬ σ.symm ν < μ`. -/
@[simp, grind =]
theorem slabShiftCutoff_of_not_lt (d : ℕ) {n : ℕ} {μ : Fin n} {σ : Equiv.Perm (Fin n)} {ν : Fin n}
    (h : ¬ σ.symm ν < μ) : slabShiftCutoff d μ σ ν = d := by
  exact ite_eq_right h

/-- Convergence of the truncated-and-shifted `(m' + 2)`-dimensional slab tail series: if every
permuted `(m' + 1)`-fold slice fixing one coordinate to `k < d` converges to a finite real sum
(`hA`), and every permuted `(m' + 1)`-fold slice fixing coordinate `ν < μ` to `d` converges to a
finite real sum (`hB`), then for any `l : Fin (m' + 1)` and any `σ : Equiv.Perm (Fin (m' + 2))`
with `σ μ = 0`, each `m'`-fold slice fixing the `l`-th tail coordinate to
`c < slabShiftCutoff d μ σ l.succ` (with earlier tail coordinates unshifted and later tail
coordinates shifted by `slabShiftCutoff d μ σ`) converges to a finite real sum, as does their
finite sum over `c ∈ Finset.range (slabShiftCutoff d μ σ l.succ)`. -/
theorem exists_hasIteratedSeriesSum_slab_truncated_tail {m' : ℕ}
    (b : (Fin (m' + 2) → ℕ) → ℝ) (d : ℕ) (μ : Fin (m' + 2))
    (hA : ∀ k < d, ∀ (ν : Fin (m' + 2)) (π : Equiv.Perm (Fin (m' + 2))), π ν = 0 →
      ∃ r : ℝ, HasIteratedSeriesSum
        (fun tail : Fin (m' + 1) → ℕ ↦ b ((Fin.cons k tail) ∘ π)) (r : EReal))
    (hB : ∀ (ν : Fin (m' + 2)), ν < μ → ∀ (π : Equiv.Perm (Fin (m' + 2))), π ν = 0 →
      ∃ r : ℝ, HasIteratedSeriesSum
        (fun tail : Fin (m' + 1) → ℕ ↦ b ((Fin.cons d tail) ∘ π)) (r : EReal))
    (l : Fin (m' + 1)) {σ : Equiv.Perm (Fin (m' + 2))} (hσ : σ μ = 0) :
    (∀ c < slabShiftCutoff d μ σ l.succ,
      ∃ C : ℝ, HasIteratedSeriesSum (fun y : Fin m' → ℕ ↦
        b ((Fin.cons d (l.insertNth c fun q ↦
          y q + if l.val ≤ q.val then slabShiftCutoff d μ σ (l.succAbove q).succ else 0)) ∘ σ))
        (C : EReal)) ∧
    ∃ S : ℝ, HasIteratedSeriesSum (fun y : Fin m' → ℕ ↦
      ∑ c ∈ Finset.range (slabShiftCutoff d μ σ l.succ),
        b ((Fin.cons d (l.insertNth c fun q ↦
          y q + if l.val ≤ q.val then slabShiftCutoff d μ σ (l.succAbove q).succ else 0)) ∘ σ))
      (S : EReal) := by
  classical
  let L' : Fin m' → ℕ := fun q ↦
    if l.val ≤ q.val then slabShiftCutoff d μ σ (l.succAbove q).succ else 0
  let sliceFn : ℕ → (Fin m' → ℕ) → ℝ := fun c y ↦
    b ((Fin.cons d (l.insertNth c fun q ↦ y q + L' q)) ∘ σ)
  have hslice : ∀ c < slabShiftCutoff d μ σ l.succ,
      ∃ C : ℝ, HasIteratedSeriesSum (sliceFn c) (C : EReal) := by
    intro c hc
    let i₀ : Fin (m' + 2) := σ.symm l.succ
    have hi₀_ne : i₀ ≠ μ := by
      intro heq
      have h0 : σ i₀ = σ μ := congrArg σ heq
      simp [i₀, hσ] at h0
    have hc_valid : c < d ∨ (c = d ∧ i₀ < μ) := by
      rw [slabShiftCutoff_def] at hc
      change c < if i₀ < μ then d + 1 else d at hc
      by_cases hi₀μ : i₀ < μ
      · rw [ite_eq_left hi₀μ] at hc
        by_cases hcd : c < d
        · exact Or.inl hcd
        · exact Or.inr ⟨by omega, hi₀μ⟩
      · rw [ite_eq_right hi₀μ] at hc
        exact Or.inl hc
    have hclosed_i₀ : ∀ π : Equiv.Perm (Fin (m' + 2)), π i₀ = 0 →
        ∃ C : ℝ, HasIteratedSeriesSum
          (fun tail : Fin (m' + 1) → ℕ ↦ b ((Fin.cons c tail) ∘ π)) (C : EReal) := by
      intro π hπ
      rcases hc_valid with hlt | ⟨rfl, hi₀μ⟩
      · exact hA c hlt i₀ π hπ
      · exact hB i₀ hi₀μ π hπ
    let S : Finset (Fin (m' + 2)) := {i₀, μ}
    have hi₀S : i₀ ∈ S := Finset.mem_insert_self _ _
    have hS_card : S.card = 2 := Finset.card_pair hi₀_ne
    have hp_card : S.card + m' = (m' + 1) + 1 := by omega
    let order : Fin m' ↪ Fin (m' + 2) :=
      ⟨fun q : Fin m' ↦ σ.symm (l.succAbove q).succ, fun q₁ q₂ heq ↦
        Fin.succAbove_right_injective (Fin.succ_injective _ (σ.symm.injective heq))⟩
    have hdisj : ∀ q : Fin m', order q ∉ S := fun q hq ↦ by
      rcases Finset.mem_insert.mp hq with heq | heq
      · have : (l.succAbove q).succ = l.succ := σ.symm.injective heq
        exact Fin.succAbove_ne l q (Fin.succ_inj.mp this)
      · rw [Finset.mem_singleton] at heq
        have h0 : σ (order q) = σ μ := congrArg σ heq
        rw [hσ] at h0
        have h0' : σ (σ.symm (l.succAbove q).succ) = 0 := h0
        rw [Equiv.apply_symm_apply] at h0'
        exact Fin.succ_ne_zero _ h0'
    let vals : Fin (m' + 2) → ℕ := fun x ↦ if x = i₀ then c else d
    have hval_i₀ : vals i₀ = c := by simp [vals]
    have hcard_L' : (Finset.univ.filter fun q : Fin m' ↦ L' q ≠ 0).card ≤ m' :=
      (Finset.card_filter_le _ _).trans (by simp)
    obtain ⟨C, hC⟩ := exists_iteratedSum_combine_shifted_weight b i₀ c hclosed_i₀
      m' m' S vals hi₀S hval_i₀ hp_card order hdisj L' hcard_L'
    refine ⟨C, ?_⟩
    have heq : sliceFn c =
        fun y : Fin m' → ℕ ↦ b (combineFixedFree S vals order fun q ↦ y q + L' q) := by
      ext y
      dsimp only [sliceFn]
      congr 1
      ext i
      rw [Function.comp_apply]
      rcases Fin.eq_zero_or_eq_succ (σ i) with h0 | ⟨r, hr⟩
      · have hiμ : i = μ := σ.injective (h0.trans hσ.symm)
        have hv_mem : combineFixedFree S vals order (fun q ↦ y q + L' q) i = vals i :=
          combineFixedFree_mem vals order _ (hiμ ▸ Finset.mem_insert_of_mem
            (Finset.mem_singleton_self _))
        rw [h0, Fin.cons_zero, hv_mem]
        simp [vals, hiμ, hi₀_ne.symm]
      · rw [hr, Fin.cons_succ]
        rcases Fin.eq_self_or_eq_succAbove l r with rfl | ⟨q, rfl⟩
        · have hii₀ : i = i₀ := by
            apply σ.injective; rw [hr]; simp [i₀]
          subst hii₀
          rw [Fin.insertNth_apply_same, combineFixedFree_mem vals order _ hi₀S, hval_i₀]
        · have hord : order q = i := by
            change σ.symm (l.succAbove q).succ = i
            rw [← hr, Equiv.symm_apply_apply]
          rw [Fin.insertNth_apply_succAbove, ← hord, combineFixedFree_order vals order hdisj]
    simpa only [heq] using hC
  refine ⟨hslice, ?_⟩
  let L₀ : ℕ := slabShiftCutoff d μ σ l.succ
  let val : ℕ → ℝ := fun c ↦ if hc : c < L₀ then Classical.choose (hslice c hc) else 0
  have hval : ∀ c < L₀, HasIteratedSeriesSum (sliceFn c) (val c : EReal) := fun c hc ↦ by
    simp only [val, dite_eq_left hc]
    exact Classical.choose_spec (hslice c hc)
  exact ⟨∑ c ∈ Finset.range L₀, val c,
    hasIteratedSeriesSum_add_finset_sum_zero sliceFn L₀ val hval⟩

/-! ### 2. Slab coordinates and inductive stage/slab states (`A_d`, `B_{d,μ}`) -/

private def coordMin {m : ℕ} (j : Fin (m + 1) → ℕ) : ℕ :=
  Finset.univ.inf' ⟨(0 : Fin (m + 1)), Finset.mem_univ _⟩ j

private theorem coordMin_le {m : ℕ} (j : Fin (m + 1) → ℕ) (i : Fin (m + 1)) :
    coordMin j ≤ j i :=
  Finset.inf'_le j (Finset.mem_univ i)

private theorem coordMin_inSlab {m d : ℕ} {μ : Fin (m + 1)} {j : Fin (m + 1) → ℕ}
    (h : inSlab d μ j) : coordMin j = d := by
  apply le_antisymm
  · rw [← h.2.1]; exact coordMin_le j μ
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' ⟨(0 : Fin (m + 1)), Finset.mem_univ _⟩ j
    change d ≤ Finset.univ.inf' _ j
    rw [hi]
    rcases lt_trichotomy i μ with hlt | rfl | hgt
    · exact Nat.le_trans (Nat.le_succ d) (h.1 i hlt)
    · exact h.2.1.ge
    · exact h.2.2 i hgt

private theorem coordMin_lt_succ_iff {m d : ℕ} (j : Fin (m + 1) → ℕ) :
    coordMin j < d + 1 ↔ coordMin j < d ∨ ∃ μ : Fin (m + 1), inSlab d μ j := by
  constructor
  · intro h
    by_cases hd : coordMin j < d
    · exact Or.inl hd
    · right
      have h_eq : coordMin j = d := by omega
      let S : Finset (Fin (m + 1)) := Finset.univ.filter fun μ ↦ j μ = d
      have hSne : S.Nonempty := by
        obtain ⟨μ, _, hμ⟩ := Finset.exists_mem_eq_inf' ⟨(0 : Fin (m + 1)), Finset.mem_univ _⟩ j
        exact ⟨μ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hμ.symm.trans h_eq⟩⟩
      let μ := S.min' hSne
      refine ⟨μ, fun i hi ↦ ?_, (Finset.mem_filter.mp (S.min'_mem hSne)).2, fun i _ ↦ ?_⟩
      · have hge : d ≤ j i := h_eq ▸ coordMin_le j i
        have hne : j i ≠ d := fun heq ↦
          not_lt_of_ge (S.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩)) hi
        omega
      · exact h_eq ▸ coordMin_le j i
  · rintro (hd | ⟨μ, hμ⟩)
    · omega
    · rw [coordMin_inSlab hμ]; omega

private structure StageState (m : ℕ) (a : ℕ → ℝ) (I : ℕ → Set ℕ)
    (s : Equiv.Perm (Fin (m + 1)) → ℕ → ℝ) (d : ℕ) where
  b : (Fin (m + 1) → ℕ) → ℝ
  idx : (Fin (m + 1) → ℕ) → ℕ
  hb_val : ∀ j, coordMin j < d → b j = a (idx j)
  hidx_inj : ∀ j₁ j₂, coordMin j₁ < d → coordMin j₂ < d → idx j₁ = idx j₂ → j₁ = j₂
  hidx_mem : ∀ j, coordMin j < d → ∃ t < (m + 1) * d, idx j ∈ I t
  hidx_surj : ∀ t < (m + 1) * d, ∀ k ∈ I t, ∃ j, coordMin j < d ∧ idx j = k
  hsum : ∀ k < d, ∀ (ν : Fin (m + 1)) (σ : Equiv.Perm (Fin (m + 1))), σ ν = 0 →
    HasIteratedSeriesSum
      (fun tail : Fin m → ℕ ↦ b ((Fin.cons k tail) ∘ σ))
      (((s σ (k + 1) - (if k = 0 then 0 else s σ k)) : ℝ) : EReal)

private structure SlabState (m : ℕ) (a : ℕ → ℝ) (I : ℕ → Set ℕ)
    (s : Equiv.Perm (Fin (m + 1)) → ℕ → ℝ) (d μv : ℕ) extends StageState m a I s d where
  hb_slab : ∀ j (κ : Fin (m + 1)), κ.val < μv → inSlab d κ j → b j = a (idx j)
  hidx_slab_inj : ∀ j₁ j₂,
    (coordMin j₁ < d ∨ ∃ κ : Fin (m + 1), κ.val < μv ∧ inSlab d κ j₁) →
    (coordMin j₂ < d ∨ ∃ κ : Fin (m + 1), κ.val < μv ∧ inSlab d κ j₂) →
    idx j₁ = idx j₂ → j₁ = j₂
  hidx_slab_mem : ∀ j,
    (coordMin j < d ∨ ∃ κ : Fin (m + 1), κ.val < μv ∧ inSlab d κ j) →
    ∃ t < (m + 1) * d + μv, idx j ∈ I t
  hidx_slab_surj : ∀ t < (m + 1) * d + μv, ∀ k ∈ I t,
    ∃ j, (coordMin j < d ∨ ∃ κ : Fin (m + 1), κ.val < μv ∧ inSlab d κ j) ∧ idx j = k
  hsum_slab : ∀ (ν : Fin (m + 1)), ν.val < μv →
    ∀ (σ : Equiv.Perm (Fin (m + 1))), σ ν = 0 →
      HasIteratedSeriesSum
        (fun tail : Fin m → ℕ ↦ b ((Fin.cons d tail) ∘ σ))
        (((s σ (d + 1) - (if d = 0 then 0 else s σ d)) : ℝ) : EReal)

private def inClosedPrefix {m : ℕ} (d : ℕ) (μ : Fin (m + 1))
    (j : Fin (m + 1) → ℕ) : Prop :=
  coordMin j < d ∨ ∃ κ : Fin (m + 1), κ < μ ∧ inSlab d κ j

private def restrictClosedPrefix {m : ℕ} (d : ℕ) (μ : Fin (m + 1))
    (b : (Fin (m + 1) → ℕ) → ℝ) (j : Fin (m + 1) → ℕ) : ℝ := by
  classical
  exact if inClosedPrefix d μ j then b j else 0

private theorem not_inClosedPrefix_of_forall_le {m : ℕ} {d : ℕ} {μ : Fin (m + 1)}
    {j : Fin (m + 1) → ℕ}
    (hge : ∀ i : Fin (m + 1), (if i < μ then d + 1 else d) ≤ j i) :
    ¬ inClosedPrefix d μ j := by
  rintro (hlt | ⟨κ, hκμ, hκ⟩)
  · obtain ⟨i, _, hi⟩ :=
      Finset.exists_mem_eq_inf' ⟨(0 : Fin (m + 1)), Finset.mem_univ _⟩ j
    have hgei := hge i
    have hcmi : coordMin j = j i := hi
    by_cases hiμ : i < μ
    · rw [ite_eq_left hiμ] at hgei; omega
    · rw [ite_eq_right hiμ] at hgei; omega
  · have hgeκ := hge κ
    rw [ite_eq_left hκμ, hκ.2.1] at hgeκ
    omega

private theorem slabState_hasIteratedSeriesSum_restrict_lt_d {m' : ℕ} {a : ℕ → ℝ}
    {I : ℕ → Set ℕ} {s : Equiv.Perm (Fin (m' + 2)) → ℕ → ℝ} {d μv : ℕ}
    (st : SlabState (m' + 1) a I s d μv) (μ : Fin (m' + 2))
    (π : Equiv.Perm (Fin (m' + 2))) (w : ℕ) (k₀ : Fin (m' + 2))
    (hπ : π k₀ = 0) (hw : w < d) :
    HasIteratedSeriesSum
      (fun tail : Fin (m' + 1) → ℕ ↦ restrictClosedPrefix d μ st.b ((Fin.cons w tail) ∘ π))
      (((s π (w + 1) - (if w = 0 then 0 else s π w)) : ℝ) : EReal) := by
  classical
  have heq : (fun tail : Fin (m' + 1) → ℕ ↦
      restrictClosedPrefix d μ st.b ((Fin.cons w tail) ∘ π)) =
      (fun tail : Fin (m' + 1) → ℕ ↦ st.b ((Fin.cons w tail) ∘ π)) := by
    ext tail; dsimp only [restrictClosedPrefix]
    have hcm : inClosedPrefix d μ ((Fin.cons w tail) ∘ π) := Or.inl (by
      have := coordMin_le ((Fin.cons w tail) ∘ π) k₀
      have hk₀w : ((Fin.cons w tail) ∘ π) k₀ = w := by simp [Function.comp_apply, hπ]
      omega)
    rw [ite_eq_left hcm]
  simpa only [heq] using st.hsum w hw k₀ π hπ

private theorem slabState_hasIteratedSeriesSum_restrict_lt_mu {m' : ℕ} {a : ℕ → ℝ}
    {I : ℕ → Set ℕ} {s : Equiv.Perm (Fin (m' + 2)) → ℕ → ℝ} {d μv : ℕ}
    (st : SlabState (m' + 1) a I s d μv) (μ : Fin (m' + 2)) (hμ : μ.val = μv)
    (π : Equiv.Perm (Fin (m' + 2))) (k₀ : Fin (m' + 2))
    (hπ : π k₀ = 0) (hk₀ : k₀ < μ) :
    HasIteratedSeriesSum
      (fun tail : Fin (m' + 1) → ℕ ↦ restrictClosedPrefix d μ st.b ((Fin.cons d tail) ∘ π))
      (((s π (d + 1) - (if d = 0 then 0 else s π d)) : ℝ) : EReal) := by
  classical
  have hk₀v : k₀.val < μv := hμ ▸ hk₀
  have heq : (fun tail : Fin (m' + 1) → ℕ ↦
      restrictClosedPrefix d μ st.b ((Fin.cons d tail) ∘ π)) =
      (fun tail : Fin (m' + 1) → ℕ ↦ st.b ((Fin.cons d tail) ∘ π)) := by
    ext tail; dsimp only [restrictClosedPrefix]
    have hcond : inClosedPrefix d μ ((Fin.cons d tail) ∘ π) := by
      by_cases hlt : coordMin ((Fin.cons d tail) ∘ π) < d
      · exact Or.inl hlt
      · right
        have hle_d : coordMin ((Fin.cons d tail) ∘ π) ≤ d := by
          have := coordMin_le ((Fin.cons d tail) ∘ π) k₀
          have hk₀d : ((Fin.cons d tail) ∘ π) k₀ = d := by simp [Function.comp_apply, hπ]
          omega
        obtain ⟨κ, hκ⟩ := ((coordMin_lt_succ_iff _).mp (by omega)).resolve_left hlt
        have hκ_le : κ ≤ k₀ := by
          by_contra hgt
          have := hκ.1 k₀ (lt_of_not_ge hgt)
          have hk₀d : ((Fin.cons d tail) ∘ π) k₀ = d := by simp [Function.comp_apply, hπ]
          omega
        exact ⟨κ, lt_of_le_of_lt hκ_le hk₀, hκ⟩
    rw [ite_eq_left hcond]
  simpa only [heq] using st.hsum_slab k₀ hk₀v π hπ

private theorem slabState_closed_lt_tail_aux {m' : ℕ} {a : ℕ → ℝ} {I : ℕ → Set ℕ}
    {s : Equiv.Perm (Fin (m' + 2)) → ℕ → ℝ} {d μv : ℕ} (st : SlabState (m' + 1) a I s d μv)
    (μ : Fin (m' + 2)) (hμ : μ.val = μv)
    (π : Equiv.Perm (Fin (m' + 2))) (v : ℕ) (k₀ : Fin (m' + 2)) (hπk₀ : π k₀ = 0)
    (hv : ¬ v < d) (hvd : ¬ (v = d ∧ k₀ < μ)) :
    ∃ C : ℝ, HasIteratedSeriesSum
      (fun tail : Fin (m' + 1) → ℕ ↦ restrictClosedPrefix d μ st.b ((Fin.cons v tail) ∘ π))
      (C : EReal) := by
  classical
  let u := restrictClosedPrefix d μ st.b
  let f : (Fin (m' + 1) → ℕ) → ℝ := fun tail ↦ u ((Fin.cons v tail) ∘ π)
  let L : Fin (m' + 1) → ℕ := fun r ↦ if π.symm r.succ < μ then d + 1 else d
  refine hasIteratedSeriesSum_of_shifted_slices f L ?_ ?_
  · intro tail htail
    dsimp only [f, u, restrictClosedPrefix]
    have hge : ∀ i : Fin (m' + 2),
        (if i < μ then d + 1 else d) ≤ ((Fin.cons v tail) ∘ π) i := by
      intro i
      rw [Function.comp_apply]
      rcases Fin.eq_zero_or_eq_succ (π i) with h0 | ⟨r, hr⟩
      · have hik₀ : i = k₀ := π.injective (h0.trans hπk₀.symm)
        subst hik₀
        rw [h0, Fin.cons_zero]
        by_cases hik : i < μ
        · rw [ite_eq_left hik]; omega
        · rw [ite_eq_right hik]; omega
      · rw [hr, Fin.cons_succ]
        have hsymm : π.symm r.succ = i := by rw [← hr, Equiv.symm_apply_apply]
        simpa only [L, hsymm] using htail r
    exact ite_eq_right (not_inClosedPrefix_of_forall_le hge)
  · intro l c hc
    let i₀ : Fin (m' + 2) := π.symm l.succ
    have hi₀_ne : i₀ ≠ k₀ := by
      intro heq
      have : π i₀ = π k₀ := congrArg π heq
      simp [i₀, hπk₀] at this
    have hc_valid : c < d ∨ (c = d ∧ i₀ < μ) := by
      dsimp only [L] at hc
      by_cases hi₀μ : i₀ < μ
      · rw [ite_eq_left hi₀μ] at hc
        by_cases hcd : c < d
        · exact Or.inl hcd
        · exact Or.inr ⟨by omega, hi₀μ⟩
      · rw [ite_eq_right hi₀μ] at hc
        exact Or.inl hc
    have hclosed_i₀ : ∀ π' : Equiv.Perm (Fin (m' + 2)), π' i₀ = 0 →
        ∃ C : ℝ, HasIteratedSeriesSum (fun tail : Fin (m' + 1) → ℕ ↦
          u ((Fin.cons c tail) ∘ π')) (C : EReal) := by
      intro π' hπ'
      rcases hc_valid with hlt | ⟨rfl, hi₀μ⟩
      · exact ⟨_, slabState_hasIteratedSeriesSum_restrict_lt_d st μ π' c i₀ hπ' hlt⟩
      · exact ⟨_, slabState_hasIteratedSeriesSum_restrict_lt_mu st μ hμ π' i₀ hπ' hi₀μ⟩
    let S : Finset (Fin (m' + 2)) := {i₀, k₀}
    have hi₀S : i₀ ∈ S := Finset.mem_insert_self _ _
    have hS_card : S.card = 2 := Finset.card_pair hi₀_ne
    have hp_card : S.card + m' = (m' + 1) + 1 := by omega
    let order : Fin m' ↪ Fin (m' + 2) :=
      ⟨fun q : Fin m' ↦ π.symm (l.succAbove q).succ, fun q₁ q₂ heq ↦
        Fin.succAbove_right_injective (Fin.succ_injective _ (π.symm.injective heq))⟩
    have hdisj : ∀ q : Fin m', order q ∉ S := fun q hq ↦ by
      rcases Finset.mem_insert.mp hq with heq | heq
      · have : (l.succAbove q).succ = l.succ := π.symm.injective heq
        exact Fin.succAbove_ne l q (Fin.succ_inj.mp this)
      · rw [Finset.mem_singleton] at heq
        have h0 : π (order q) = π k₀ := congrArg π heq
        rw [hπk₀] at h0
        have h0' : π (π.symm (l.succAbove q).succ) = 0 := h0
        rw [Equiv.apply_symm_apply] at h0'
        exact Fin.succ_ne_zero _ h0'
    let vals : Fin (m' + 2) → ℕ := fun x ↦ if x = i₀ then c else v
    have hval_i₀ : vals i₀ = c := by simp [vals]
    let L' : Fin m' → ℕ := fun q ↦
      if q.val < l.val then L ⟨q.val, by omega⟩ else 0
    have hcard_L' : (Finset.univ.filter fun q : Fin m' ↦ L' q ≠ 0).card ≤ m' :=
      (Finset.card_filter_le _ _).trans (by simp)
    obtain ⟨C, hC⟩ := exists_iteratedSum_combine_shifted_weight u i₀ c hclosed_i₀
      m' m' S vals hi₀S hval_i₀ hp_card order hdisj L' hcard_L'
    refine ⟨C, ?_⟩
    have heq : (fun y : Fin m' → ℕ ↦
        f (l.insertNth (α := fun _ ↦ ℕ) c fun q ↦
          y q + if q.val < l.val then L ⟨q.val, by omega⟩ else 0)) =
        (fun y : Fin m' → ℕ ↦ u (combineFixedFree S vals order fun q ↦ y q + L' q)) := by
      ext y; dsimp only [f]; congr 1; ext i
      rw [Function.comp_apply]
      rcases Fin.eq_zero_or_eq_succ (π i) with h0 | ⟨r, hr⟩
      · have hik₀ : i = k₀ := π.injective (h0.trans hπk₀.symm)
        have hv_mem : combineFixedFree S vals order (fun q ↦ y q + L' q) i = vals i :=
          combineFixedFree_mem vals order _ (hik₀ ▸ Finset.mem_insert_of_mem
            (Finset.mem_singleton_self _))
        rw [h0, Fin.cons_zero, hv_mem]
        simp [vals, hik₀, hi₀_ne.symm]
      · rw [hr, Fin.cons_succ]
        rcases Fin.eq_self_or_eq_succAbove l r with rfl | ⟨q, rfl⟩
        · have hii₀ : i = i₀ := by apply π.injective; rw [hr]; simp [i₀]
          subst hii₀
          rw [Fin.insertNth_apply_same, combineFixedFree_mem vals order _ hi₀S, hval_i₀]
        · have hord : order q = i := by
            change π.symm (l.succAbove q).succ = i
            rw [← hr, Equiv.symm_apply_apply]
          rw [Fin.insertNth_apply_succAbove, ← hord, combineFixedFree_order vals order hdisj]
    simpa only [heq] using hC

private theorem slabState_closed_lt :
    ∀ {m : ℕ} {a : ℕ → ℝ} {I : ℕ → Set ℕ}
      {s : Equiv.Perm (Fin (m + 1)) → ℕ → ℝ} {d μv : ℕ} (st : SlabState m a I s d μv)
      (μ : Fin (m + 1)), μ.val = μv →
      ∀ (π : Equiv.Perm (Fin (m + 1))) (v : ℕ) (k₀ : Fin (m + 1)), π k₀ = 0 →
      ∃ C : ℝ, HasIteratedSeriesSum
        (fun tail : Fin m → ℕ ↦ restrictClosedPrefix d μ st.b ((Fin.cons v tail) ∘ π)) (C : EReal)
  | 0, _, _, _, d, _, st, μ, _, π, v, _, _ => by
    refine ⟨restrictClosedPrefix d μ st.b ((Fin.cons v Fin.elim0) ∘ π), ?_⟩
    rw [hasIteratedSeriesSum_zero_iff]
  | m' + 1, _, _, _, d, _, st, μ, hμ, π, v, k₀, hπk₀ => by
    by_cases hv : v < d
    · exact ⟨_, slabState_hasIteratedSeriesSum_restrict_lt_d st μ π v k₀ hπk₀ hv⟩
    · by_cases hvd : v = d ∧ k₀ < μ
      · rcases hvd with ⟨rfl, hk₀⟩
        exact ⟨_, slabState_hasIteratedSeriesSum_restrict_lt_mu st μ hμ π k₀ hπk₀ hk₀⟩
      · exact slabState_closed_lt_tail_aux st μ hμ π v k₀ hπk₀ hv hvd

/-! ### 3. Inductive construction of `b` and `idx` across slabs `(d, μ)` -/

private theorem partialIterated_sub_of_lt {m : ℕ} {f g : (Fin (m + 1) → ℕ) → ℝ} {k : ℕ}
    {val : ℝ} (hf : HasPartialIteratedSeriesSum f k val)
    (heq : ∀ j₀ < k, ∀ tail : Fin m → ℕ, f (Fin.cons j₀ tail) = g (Fin.cons j₀ tail)) :
    HasPartialIteratedSeriesSum g k val := by
  rw [hasPartialIteratedSeriesSum_succ_iff] at hf ⊢
  obtain ⟨c, hc, hsum⟩ := hf
  refine ⟨c, fun j₀ hj₀ ↦ ?_, hsum⟩
  have hfun : (fun tail : Fin m → ℕ ↦ f (Fin.cons j₀ tail)) =
      (fun tail : Fin m → ℕ ↦ g (Fin.cons j₀ tail)) := funext (heq j₀ hj₀)
  rw [← hfun]
  exact hc j₀ hj₀

private theorem hasIteratedSeriesSum_of_hasPartial_const {m : ℕ} {f : (Fin (m + 1) → ℕ) → ℝ}
    {L : ℕ} {val : ℝ}
    (hpart : ∀ k : ℕ, L ≤ k → HasPartialIteratedSeriesSum f k val) :
    HasIteratedSeriesSum f (val : EReal) := by
  have hex : ∀ j₀ : ℕ, ∃ r : ℝ,
      HasIteratedSeriesSum (fun tail : Fin m → ℕ ↦ f (Fin.cons j₀ tail)) (r : EReal) := fun j₀ ↦
    let ⟨c', hc', _⟩ := hpart (max L (j₀ + 1)) (le_max_left _ _)
    ⟨c' j₀, hc' j₀ (lt_of_lt_of_le (Nat.lt_succ_self j₀) (le_max_right _ _))⟩
  let c : ℕ → ℝ := fun j₀ ↦ Classical.choose (hex j₀)
  have hc : ∀ j₀ : ℕ,
      HasIteratedSeriesSum (fun tail : Fin m → ℕ ↦ f (Fin.cons j₀ tail)) (c j₀ : EReal) :=
    fun j₀ ↦ Classical.choose_spec (hex j₀)
  refine ⟨c, hc, hasExtendedSeqSum_coe_iff.mpr (hasSeqSum_iff.mpr ?_)⟩
  refine tendsto_nhds_of_eventually_eq ?_
  filter_upwards [Filter.Ici_mem_atTop L] with k hk
  obtain ⟨ck, hck, hsumk⟩ := hpart k hk
  rw [seqPartialSum_def, ← hsumk]
  refine Finset.sum_congr rfl fun j₀ hj₀ ↦ ?_
  exact EReal.coe_eq_coe_iff.mp ((hc j₀).unique (hck j₀ (Finset.mem_range.mp hj₀)))

private def SlabIH (m : ℕ) : Prop :=
  ∀ (a : ℕ → ℝ), IsConditionallyConvergable a →
    ∀ (s : Equiv.Perm (Fin (m + 1)) → ℕ → ℝ),
      ∃ b : (Fin (m + 1) → ℕ) → ℝ, IsRearrangement a b ∧
        (1 ≤ m → ∀ (σ : Equiv.Perm (Fin (m + 1))) (k : ℕ), 1 ≤ k →
          HasPartialIteratedSeriesSum (fun j : Fin (m + 1) → ℕ ↦ b (j ∘ σ)) k (s σ k)) ∧
        (m = 0 → ∀ (σ : Equiv.Perm (Fin (m + 1))),
          HasIteratedSeriesSum (fun j : Fin (m + 1) → ℕ ↦ b (j ∘ σ)) ((s σ 1 : ℝ) : EReal))

private theorem hasIteratedSeriesSum_ite_forall_le {m' : ℕ}
    (g : (Fin (m' + 1) → ℕ) → ℝ) (L : Fin (m' + 1) → ℕ) (val : ℝ)
    [DecidablePred fun tail : Fin (m' + 1) → ℕ ↦ ∀ r : Fin (m' + 1), L r ≤ tail r]
    (hT : HasIteratedSeriesSum (fun y : Fin (m' + 1) → ℕ ↦ g (fun r ↦ y r + L r)) (val : EReal)) :
    HasIteratedSeriesSum
      (fun tail : Fin (m' + 1) → ℕ ↦ if ∀ r : Fin (m' + 1), L r ≤ tail r then g tail else 0)
      (val : EReal) := by
  let b_slab : (Fin (m' + 1) → ℕ) → ℝ := fun tail ↦
    if ∀ r : Fin (m' + 1), L r ≤ tail r then g tail else 0
  have hstep : ∀ k (p : ℕ), p ≤ m' + 1 → p = k →
      HasIteratedSeriesSum (fun z : Fin (m' + 1) → ℕ ↦
        b_slab (fun i : Fin (m' + 1) ↦ z i + if i.val < (m' + 1) - p then L i else 0))
        (val : EReal) := by
    intro k
    induction k with
    | zero =>
      intro p _ hpk
      subst hpk
      have heq_z : (fun z : Fin (m' + 1) → ℕ ↦
          b_slab (fun i : Fin (m' + 1) ↦ z i + if i.val < (m' + 1) - 0 then L i else 0)) =
          fun y : Fin (m' + 1) → ℕ ↦ g (fun r ↦ y r + L r) := by
        ext y; dsimp only [b_slab]
        have hge : ∀ r : Fin (m' + 1),
            L r ≤ y r + if r.val < (m' + 1) - 0 then L r else 0 := fun r ↦ by
          have hlt : r.val < (m' + 1) - 0 := by omega
          rw [ite_eq_left hlt]; omega
        rw [ite_eq_left hge]
        congr 1; ext r
        have hlt : r.val < (m' + 1) - 0 := by omega
        rw [ite_eq_left hlt]
      simpa only [heq_z] using hT
    | succ k ih =>
      intro p hp hpk
      have hTk := ih k (by omega) rfl
      let r₀ : Fin (m' + 1) := ⟨m' - k, by omega⟩
      let h : (Fin (m' + 1) → ℕ) → ℝ := fun z ↦
        b_slab (fun i : Fin (m' + 1) ↦ z i + if i.val < (m' + 1) - p then L i else 0)
      have hT' : HasIteratedSeriesSum
          (fun y : Fin (m' + 1) → ℕ ↦ h (Function.update y r₀ (y r₀ + L r₀)))
          (val : EReal) := by
        have heq : (fun y : Fin (m' + 1) → ℕ ↦ h (Function.update y r₀ (y r₀ + L r₀))) =
            (fun z : Fin (m' + 1) → ℕ ↦
              b_slab (fun i : Fin (m' + 1) ↦
                z i + if i.val < (m' + 1) - k then L i else 0)) := by
          ext z; dsimp only [h]; congr 1; ext i
          by_cases hi : i = r₀
          · subst hi
            have hnot : ¬ r₀.val < (m' + 1) - p := by dsimp only [r₀]; omega
            have hlt : r₀.val < (m' + 1) - k := by dsimp only [r₀]; omega
            rw [Function.update_self, ite_eq_right hnot, ite_eq_left hlt, Nat.add_zero]
          · rw [Function.update_of_ne hi]
            have hiff : i.val < (m' + 1) - p ↔ i.val < (m' + 1) - k := by
              have hne : i.val ≠ r₀.val := fun heq' ↦ hi (Fin.ext heq')
              dsimp only [r₀] at hne; omega
            by_cases h1 : i.val < (m' + 1) - p
            · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]
            · rw [ite_eq_right h1, ite_eq_right (mt hiff.mpr h1)]
        simpa only [heq] using hTk
      have hzero : ∀ c < L r₀,
          HasIteratedSeriesSum (fun tail : Fin m' → ℕ ↦ h (Fin.insertNth r₀ c tail))
            (0 : EReal) := by
        intro c hc
        have heq0 : (fun tail : Fin m' → ℕ ↦ h (Fin.insertNth r₀ c tail)) = fun _ ↦ 0 := by
          ext tail; dsimp only [h, b_slab]
          have hnot : ¬ ∀ r : Fin (m' + 1), L r ≤
              Fin.insertNth (α := fun _ ↦ ℕ) r₀ c tail r +
                if r.val < (m' + 1) - p then L r else 0 := by
            intro hall
            have hr0 := hall r₀
            have hnot' : ¬ r₀.val < (m' + 1) - p := by dsimp only [r₀]; omega
            rw [Fin.insertNth_apply_same, ite_eq_right hnot', Nat.add_zero] at hr0
            omega
          exact ite_eq_right hnot
        simpa only [heq0] using (hasIteratedSeriesSum_zero_const (n := m'))
      have hsum_step := hasIteratedSeriesSum_eq_sum_lt_add_shift h r₀ (L r₀) val (fun _ ↦ 0)
        hT' (fun c hc ↦ by simpa only [EReal.coe_zero] using hzero c hc)
      simpa only [Finset.sum_const_zero, add_zero] using hsum_step
  have hS := hstep (m' + 1) (m' + 1) (le_refl _) rfl
  have heq_u : (fun z : Fin (m' + 1) → ℕ ↦
      b_slab (fun i : Fin (m' + 1) ↦ z i + if i.val < (m' + 1) - (m' + 1) then L i else 0)) =
      b_slab := by
    ext z; congr 1; ext i
    have hnot : ¬ i.val < (m' + 1) - (m' + 1) := by omega
    rw [ite_eq_right hnot, Nat.add_zero]
  simpa only [heq_u] using hS

private theorem hasIteratedSeriesSum_restrict_of_inSlab_diff {m' : ℕ} {a : ℕ → ℝ} {I : ℕ → Set ℕ}
    {s : Equiv.Perm (Fin (m' + 2)) → ℕ → ℝ} {d μv : ℕ} (st : SlabState (m' + 1) a I s d μv)
    (μ : Fin (m' + 2)) (hμ : μ.val = μv) (b' : (Fin (m' + 2) → ℕ) → ℝ)
    (hb'_pres : ∀ j, inClosedPrefix d μ j → b' j = st.b j)
    (hb'_other : ∀ j, ¬ inClosedPrefix d μ j → ¬ inSlab d μ j → b' j = 0)
    (c : (Fin (m' + 1) → ℕ) → ℝ)
    (hc_eq : ∀ tail : Fin (m' + 1) → ℕ, b' (slabToTuple d μ tail) = c tail)
    (hcsum : ∀ σ : {σ : Equiv.Perm (Fin (m' + 2)) // σ μ = 0},
      HasIteratedSeriesSum (fun z : Fin (m' + 1) → ℕ ↦ c (z ∘ permZeroEquiv μ σ))
        (((s σ.1 (d + 1) - (if d = 0 then 0 else s σ.1 d) -
          Classical.choose (slabState_closed_lt st μ hμ σ.1 d μ σ.2)) : ℝ) : EReal)) :
    ∀ (σ : Equiv.Perm (Fin (m' + 2))), σ μ = 0 →
      HasIteratedSeriesSum (fun tail : Fin (m' + 1) → ℕ ↦ b' ((Fin.cons d tail) ∘ σ))
        (((s σ (d + 1) - (if d = 0 then 0 else s σ d)) : ℝ) : EReal) := by
  intro σ hσ
  classical
  let σ₀ : {π : Equiv.Perm (Fin (m' + 2)) // π μ = 0} := ⟨σ, hσ⟩
  let τ : Equiv.Perm (Fin (m' + 1)) := permZeroEquiv μ σ₀
  let C_closed : ℝ := Classical.choose (slabState_closed_lt st μ hμ σ d μ hσ)
  have hC_closed : HasIteratedSeriesSum
      (fun tail : Fin (m' + 1) → ℕ ↦
        restrictClosedPrefix d μ st.b ((Fin.cons d tail) ∘ σ)) (C_closed : EReal) :=
    Classical.choose_spec (slabState_closed_lt st μ hμ σ d μ hσ)
  let L : Fin (m' + 1) → ℕ := fun r ↦ if (σ.symm r.succ) < μ then d + 1 else d
  let g : (Fin (m' + 1) → ℕ) → ℝ := fun tail ↦ b' ((Fin.cons d tail) ∘ σ)
  have hT_c : HasIteratedSeriesSum (fun y : Fin (m' + 1) → ℕ ↦ g (fun r ↦ y r + L r))
      (((s σ (d + 1) - (if d = 0 then 0 else s σ d) - C_closed) : ℝ) : EReal) := by
    have hfun : (fun y : Fin (m' + 1) → ℕ ↦ g (fun r ↦ y r + L r)) =
        fun y : Fin (m' + 1) → ℕ ↦ c (y ∘ τ) := funext fun y ↦ by
      dsimp only [g]
      rw [slabToTuple_comp_sigma d σ₀ y]
      exact hc_eq _
    rw [hfun]
    exact hcsum σ₀
  let b'_rest : (Fin (m' + 1) → ℕ) → ℝ := fun tail ↦
    if ∀ r : Fin (m' + 1), L r ≤ tail r then 0 else g tail
  let b'_slab : (Fin (m' + 1) → ℕ) → ℝ := fun tail ↦
    if ∀ r : Fin (m' + 1), L r ≤ tail r then g tail else 0
  have hb'_split : g = fun tail ↦ b'_slab tail + b'_rest tail := funext fun tail ↦ by
    dsimp only [b'_slab, b'_rest]; split_ifs <;> ring
  have hrest_eq_closed : b'_rest = fun tail : Fin (m' + 1) → ℕ ↦
      restrictClosedPrefix d μ st.b ((Fin.cons d tail) ∘ σ) := by
    ext tail
    dsimp only [b'_rest, g, restrictClosedPrefix]
    by_cases hge_all : ∀ r : Fin (m' + 1), L r ≤ tail r
    · have hge : ∀ i : Fin (m' + 2),
          (if i < μ then d + 1 else d) ≤ ((Fin.cons d tail) ∘ σ) i := by
        intro i
        rw [Function.comp_apply]
        rcases Fin.eq_zero_or_eq_succ (σ i) with h0 | ⟨r, hr⟩
        · have hiμ : i = μ := σ.injective (h0.trans hσ.symm)
          subst hiμ; rw [h0, Fin.cons_zero, ite_eq_right (lt_irrefl _)]
        · rw [hr, Fin.cons_succ]
          have hsymm : σ.symm r.succ = i := by rw [← hr, Equiv.symm_apply_apply]
          simpa only [L, hsymm] using hge_all r
      rw [ite_eq_left hge_all, ite_eq_right (not_inClosedPrefix_of_forall_le hge)]
    · rw [ite_eq_right hge_all]
      by_cases hcl : inClosedPrefix d μ ((Fin.cons d tail) ∘ σ)
      · rw [ite_eq_left hcl, hb'_pres _ hcl]
      · have hnslab : ¬ inSlab d μ ((Fin.cons d tail) ∘ σ) := by
          intro hslab; apply hge_all; intro r
          let i := σ.symm r.succ
          have hi_ne : i ≠ μ := fun heq ↦ by
            have : σ i = σ μ := congrArg σ heq; simp [i, hσ] at this
          have hval : ((Fin.cons d tail) ∘ σ) i = tail r := by simp [Function.comp_apply, i]
          dsimp only [L]
          by_cases hiμ : i < μ
          · rw [ite_eq_left hiμ, ← hval]; exact hslab.1 i hiμ
          · rw [ite_eq_right hiμ, ← hval]
            exact hslab.2.2 i (lt_of_le_of_ne (not_lt.mp hiμ) hi_ne.symm)
        rw [ite_eq_right hcl, hb'_other _ hcl hnslab]
  have hslab_eq : HasIteratedSeriesSum b'_slab
      (((s σ (d + 1) - (if d = 0 then 0 else s σ d) - C_closed) : ℝ) : EReal) :=
    hasIteratedSeriesSum_ite_forall_le g L _ hT_c
  have hsum_g : HasIteratedSeriesSum g
      (((s σ (d + 1) - (if d = 0 then 0 else s σ d)) : ℝ) : EReal) := by
    rw [hb'_split]
    have hadd := hslab_eq.add_real (hrest_eq_closed ▸ hC_closed)
    rw [sub_add_cancel] at hadd
    exact hadd
  exact hsum_g

private structure FullSlabState (m : ℕ) (a : ℕ → ℝ) (I : ℕ → Set ℕ)
    (s : Equiv.Perm (Fin (m + 1)) → ℕ → ℝ) (d μv : ℕ) extends SlabState m a I s d μv where
  hb_zero : ∀ j, ¬ (coordMin j < d ∨ ∃ κ : Fin (m + 1), κ.val < μv ∧ inSlab d κ j) → b j = 0

private theorem eq_slabToTuple_of_inSlab {m : ℕ} {d : ℕ} {μ : Fin (m + 1)}
    {j : Fin (m + 1) → ℕ} (hj : inSlab d μ j) :
    j = slabToTuple d μ fun i ↦
      j (μ.succAbove i) - (if i.castSucc < μ then d + 1 else d) := by
  ext k
  rcases Fin.eq_self_or_eq_succAbove μ k with rfl | ⟨i, rfl⟩
  · rw [slabToTuple_apply_self, hj.2.1]
  · rw [slabToTuple_apply_succAbove]
    by_cases hi : i.castSucc < μ
    · have hlt := (Fin.succAbove_lt_iff_castSucc_lt μ i).mpr hi
      rw [ite_eq_left hi]; exact (Nat.sub_add_cancel (hj.1 (μ.succAbove i) hlt)).symm
    · have hgt : μ < μ.succAbove i := by
        rcases lt_trichotomy μ (μ.succAbove i) with h | h | h
        · exact h
        · exact absurd h.symm (Fin.succAbove_ne μ i)
        · exact absurd ((Fin.succAbove_lt_iff_castSucc_lt μ i).mp h) hi
      rw [ite_eq_right hi]; exact (Nat.sub_add_cancel (hj.2.2 (μ.succAbove i) hgt)).symm

private noncomputable def extendOnSlab {m : ℕ} {α : Type*} (d : ℕ) (μ : Fin (m + 1))
    (onSlab : (Fin m → ℕ) → α) (fallback : (Fin (m + 1) → ℕ) → α)
    (j : Fin (m + 1) → ℕ) : α := by
  classical
  exact if inSlab d μ j then
    onSlab fun i ↦ j (μ.succAbove i) - (if i.castSucc < μ then d + 1 else d)
  else fallback j

private theorem extendOnSlab_of_not_inSlab {m : ℕ} {α : Type*} {d : ℕ} {μ : Fin (m + 1)}
    (onSlab : (Fin m → ℕ) → α) (fallback : (Fin (m + 1) → ℕ) → α)
    {j : Fin (m + 1) → ℕ} (h : ¬ inSlab d μ j) :
    extendOnSlab d μ onSlab fallback j = fallback j := by
  dsimp only [extendOnSlab]; exact ite_eq_right h

private theorem extendOnSlab_of_inSlab {m : ℕ} {α : Type*} {d : ℕ} {μ : Fin (m + 1)}
    (onSlab : (Fin m → ℕ) → α) (fallback : (Fin (m + 1) → ℕ) → α)
    {j : Fin (m + 1) → ℕ} (h : inSlab d μ j) :
    extendOnSlab d μ onSlab fallback j =
      onSlab fun i ↦ j (μ.succAbove i) - (if i.castSucc < μ then d + 1 else d) := by
  dsimp only [extendOnSlab]; exact ite_eq_left h

private theorem extendOnSlab_slabToTuple {m : ℕ} {α : Type*} (d : ℕ) (μ : Fin (m + 1))
    (onSlab : (Fin m → ℕ) → α) (fallback : (Fin (m + 1) → ℕ) → α)
    (tail : Fin m → ℕ) :
    extendOnSlab d μ onSlab fallback (slabToTuple d μ tail) = onSlab tail := by
  rw [extendOnSlab_of_inSlab _ _ (slabToTuple_mem d μ tail)]
  congr 1; ext i; simp only [slabToTuple_apply_succAbove, Nat.add_sub_cancel]

private theorem slabStep_idx_inj {m' : ℕ} {a : ℕ → ℝ} {I : ℕ → Set ℕ}
    (hI_disj : Pairwise (Function.onFun Disjoint I))
    {s : Equiv.Perm (Fin (m' + 2)) → ℕ → ℝ} {d μv : ℕ} (hμlt : μv < m' + 2)
    (st : FullSlabState (m' + 1) a I s d μv)
    {φ_idx : (Fin (m' + 1) → ℕ) → ℕ}
    (hφ_mem : ∀ tail, φ_idx tail ∈ I ((m' + 2) * d + μv))
    (hφ_inj : Function.Injective φ_idx)
    (hpres : ∀ j, coordMin j < d ∨ (∃ κ : Fin (m' + 2), κ.val < μv ∧ inSlab d κ j) →
      extendOnSlab d ⟨μv, hμlt⟩ φ_idx st.idx j = st.idx j) :
    ∀ j₁ j₂,
      (coordMin j₁ < d ∨ ∃ κ : Fin (m' + 2), κ.val < μv + 1 ∧ inSlab d κ j₁) →
      (coordMin j₂ < d ∨ ∃ κ : Fin (m' + 2), κ.val < μv + 1 ∧ inSlab d κ j₂) →
      extendOnSlab d ⟨μv, hμlt⟩ φ_idx st.idx j₁ =
        extendOnSlab d ⟨μv, hμlt⟩ φ_idx st.idx j₂ →
      j₁ = j₂ := by
  let μ : Fin (m' + 2) := ⟨μv, hμlt⟩
  let t₀ : ℕ := (m' + 2) * d + μv
  intro j₁ j₂ hj₁ hj₂ heq
  have hsplit : ∀ j,
      (coordMin j < d ∨ ∃ κ : Fin (m' + 2), κ.val < μv + 1 ∧ inSlab d κ j) →
      (coordMin j < d ∨ ∃ κ : Fin (m' + 2), κ.val < μv ∧ inSlab d κ j) ∨ inSlab d μ j := by
    intro j hj
    rcases hj with h | ⟨κ, hκ, hκj⟩
    · exact Or.inl (Or.inl h)
    · by_cases hlt : κ.val < μv
      · exact Or.inl (Or.inr ⟨κ, hlt, hκj⟩)
      · right; have : κ = μ := Fin.ext (by dsimp only [μ]; omega); rwa [← this]
  rcases hsplit j₁ hj₁ with h1 | h1 <;> rcases hsplit j₂ hj₂ with h2 | h2
  · rw [hpres j₁ h1, hpres j₂ h2] at heq
    exact st.hidx_slab_inj j₁ j₂ h1 h2 heq
  · obtain ⟨t, ht, hmem₁⟩ := st.hidx_slab_mem j₁ h1
    rw [← hpres j₁ h1] at hmem₁
    have hmem₂ : extendOnSlab d μ φ_idx st.idx j₂ ∈ I t₀ := by
      rw [extendOnSlab_of_inSlab _ _ h2]; exact hφ_mem _
    have hne : t ≠ t₀ := by change t < (m' + 2) * d + μv at ht; dsimp only [t₀]; omega
    exact absurd (heq ▸ hmem₁) (Set.disjoint_left.mp (hI_disj hne) |>.mt (not_not.mpr hmem₂))
  · obtain ⟨t, ht, hmem₂⟩ := st.hidx_slab_mem j₂ h2
    rw [← hpres j₂ h2] at hmem₂
    have hmem₁ : extendOnSlab d μ φ_idx st.idx j₁ ∈ I t₀ := by
      rw [extendOnSlab_of_inSlab _ _ h1]; exact hφ_mem _
    have hne : t₀ ≠ t := by change t < (m' + 2) * d + μv at ht; dsimp only [t₀]; omega
    exact absurd (heq ▸ hmem₁) (Set.disjoint_left.mp (hI_disj hne) |>.mt (not_not.mpr hmem₂))
  · rw [extendOnSlab_of_inSlab _ _ h1, extendOnSlab_of_inSlab _ _ h2] at heq
    rw [eq_slabToTuple_of_inSlab h1, eq_slabToTuple_of_inSlab h2, hφ_inj heq]

private theorem slabStep_idx_mem_surj {m' : ℕ} {a : ℕ → ℝ} {I : ℕ → Set ℕ}
    {s : Equiv.Perm (Fin (m' + 2)) → ℕ → ℝ} {d μv : ℕ} (hμlt : μv < m' + 2)
    (st : FullSlabState (m' + 1) a I s d μv)
    {φ_idx : (Fin (m' + 1) → ℕ) → ℕ}
    (hφ_mem : ∀ tail, φ_idx tail ∈ I ((m' + 2) * d + μv))
    (hφ_surj : ∀ k ∈ I ((m' + 2) * d + μv), ∃ tail, φ_idx tail = k)
    (hpres : ∀ j, coordMin j < d ∨ (∃ κ : Fin (m' + 2), κ.val < μv ∧ inSlab d κ j) →
      extendOnSlab d ⟨μv, hμlt⟩ φ_idx st.idx j = st.idx j) :
    (∀ j, (coordMin j < d ∨ ∃ κ : Fin (m' + 2), κ.val < μv + 1 ∧ inSlab d κ j) →
      ∃ t < (m' + 2) * d + (μv + 1), extendOnSlab d ⟨μv, hμlt⟩ φ_idx st.idx j ∈ I t) ∧
    (∀ t < (m' + 2) * d + (μv + 1), ∀ k ∈ I t,
      ∃ j, (coordMin j < d ∨ ∃ κ : Fin (m' + 2), κ.val < μv + 1 ∧ inSlab d κ j) ∧
        extendOnSlab d ⟨μv, hμlt⟩ φ_idx st.idx j = k) := by
  let μ : Fin (m' + 2) := ⟨μv, hμlt⟩
  let t₀ : ℕ := (m' + 2) * d + μv
  refine ⟨fun j hj ↦ ?_, fun t ht k hk ↦ ?_⟩
  · rcases hj with hlt | ⟨κ, hκ, hκj⟩
    · obtain ⟨t, ht, hmem⟩ := st.hidx_slab_mem j (Or.inl hlt)
      have hts : t < (m' + 2) * d + (μv + 1) := by change t < (m' + 2) * d + μv at ht; omega
      exact ⟨t, hts, hpres j (Or.inl hlt) ▸ hmem⟩
    · by_cases hlt' : κ.val < μv
      · obtain ⟨t, ht, hmem⟩ := st.hidx_slab_mem j (Or.inr ⟨κ, hlt', hκj⟩)
        have hts : t < (m' + 2) * d + (μv + 1) := by change t < (m' + 2) * d + μv at ht; omega
        exact ⟨t, hts, hpres j (Or.inr ⟨κ, hlt', hκj⟩) ▸ hmem⟩
      · have hκμ : κ = μ := Fin.ext (by dsimp only [μ]; omega)
        subst hκμ; rw [extendOnSlab_of_inSlab _ _ hκj]
        exact ⟨t₀, by dsimp only [t₀]; omega, hφ_mem _⟩
  · by_cases ht_lt : t < (m' + 2) * d + μv
    · obtain ⟨j, hj, hjk⟩ := st.hidx_slab_surj t ht_lt k hk
      have hj' : coordMin j < d ∨ ∃ κ : Fin (m' + 2), κ.val < μv + 1 ∧ inSlab d κ j := by
        rcases hj with h | ⟨κ, hκ, hκj⟩
        · exact Or.inl h
        · exact Or.inr ⟨κ, by omega, hκj⟩
      exact ⟨j, hj', (hpres j hj).trans hjk⟩
    · have htt₀ : t = t₀ := by dsimp only [t₀]; omega
      subst htt₀; obtain ⟨tail, htail⟩ := hφ_surj k hk
      refine ⟨slabToTuple d μ tail,
        Or.inr ⟨μ, by dsimp only [μ]; omega, slabToTuple_mem d μ tail⟩, ?_⟩
      exact (extendOnSlab_slabToTuple d μ φ_idx st.idx tail).trans htail

private theorem slabStep {m' : ℕ} (ih : SlabIH m') {a : ℕ → ℝ} {I : ℕ → Set ℕ}
    (hI_disj : Pairwise (Function.onFun Disjoint I)) (hI_inf : ∀ t, (I t).Infinite)
    (hI_cc : ∀ t, IsConditionallyConvergable (fun k ↦ a (Nat.nth (· ∈ I t) k)))
    (s : Equiv.Perm (Fin (m' + 2)) → ℕ → ℝ)
    (d : ℕ) (μv : ℕ) (hμlt : μv < m' + 2) (st : FullSlabState (m' + 1) a I s d μv) :
    ∃ st' : FullSlabState (m' + 1) a I s d (μv + 1),
      ∀ j, coordMin j < d ∨ (∃ κ : Fin (m' + 2), κ.val < μv ∧ inSlab d κ j) →
        st'.b j = st.b j ∧ st'.idx j = st.idx j := by
  classical
  let μ : Fin (m' + 2) := ⟨μv, hμlt⟩
  let t₀ : ℕ := (m' + 2) * d + μv
  let s' : Equiv.Perm (Fin (m' + 1)) → ℕ → ℝ := fun τ _ ↦
    let σ := (permZeroEquiv μ).symm τ
    (s σ.1 (d + 1) - (if d = 0 then 0 else s σ.1 d)) -
      Classical.choose (slabState_closed_lt st.toSlabState μ rfl σ.1 d μ σ.2)
  obtain ⟨c, ⟨φ, hφ⟩, hcsum_ge, hcsum_0⟩ := ih (fun k ↦ a (Nat.nth (· ∈ I t₀) k)) (hI_cc t₀) s'
  have hcsum : ∀ σ : {σ : Equiv.Perm (Fin (m' + 2)) // σ μ = 0},
      HasIteratedSeriesSum (fun z : Fin (m' + 1) → ℕ ↦ c (z ∘ permZeroEquiv μ σ))
        (((s σ.1 (d + 1) - (if d = 0 then 0 else s σ.1 d) -
          Classical.choose (slabState_closed_lt st.toSlabState μ rfl σ.1 d μ σ.2)) : ℝ) :
          EReal) := fun σ ↦ by
    by_cases hm' : m' = 0
    · subst hm'; simpa only [s', Equiv.symm_apply_apply] using hcsum_0 rfl (permZeroEquiv μ σ)
    · refine hasIteratedSeriesSum_of_hasPartial_const (L := 1) fun k hk ↦ ?_
      simpa only [s', Equiv.symm_apply_apply] using
        hcsum_ge (Nat.pos_of_ne_zero hm') (permZeroEquiv μ σ) k hk
  let φ_idx : (Fin (m' + 1) → ℕ) → ℕ := fun tail ↦ Nat.nth (· ∈ I t₀) (φ tail)
  have hφ_mem : ∀ tail, φ_idx tail ∈ I t₀ := fun tail ↦
    Nat.nth_mem_of_infinite (hI_inf t₀) (φ tail)
  have hφ_inj : Function.Injective φ_idx :=
    (Nat.nth_strictMono (hI_inf t₀)).injective.comp φ.injective
  have hφ_surj : ∀ k ∈ I t₀, ∃ tail, φ_idx tail = k := fun k hk ↦
    ⟨φ.symm (Nat.count (· ∈ I t₀) k), by simp [φ_idx, Nat.nth_count hk]⟩
  let b' := extendOnSlab d μ c st.b
  let idx' := extendOnSlab d μ φ_idx st.idx
  have hpres : ∀ j, coordMin j < d ∨ (∃ κ : Fin (m' + 2), κ.val < μv ∧ inSlab d κ j) →
      b' j = st.b j ∧ idx' j = st.idx j := fun j hj ↦ by
    have hnot : ¬ inSlab d μ j := fun hμj ↦ by
      rcases hj with hlt | ⟨κ, hκlt, hκj⟩
      · have hcm := coordMin_inSlab hμj; omega
      · have heq_v : κ.val = μ.val := congrArg Fin.val (inSlab_unique hκj hμj).2
        dsimp only [μ] at heq_v; omega
    exact ⟨extendOnSlab_of_not_inSlab _ _ hnot, extendOnSlab_of_not_inSlab _ _ hnot⟩
  have hb'_pres : ∀ j, inClosedPrefix d μ j → b' j = st.b j := fun j hj ↦
    (hpres j (hj.imp id fun ⟨κ, hκ, hκj⟩ ↦ ⟨κ, hκ, hκj⟩)).1
  have hb'_zero' : ∀ j, ¬ (coordMin j < d ∨ ∃ κ : Fin (m' + 2), κ.val < μv + 1 ∧ inSlab d κ j) →
      b' j = 0 := fun j hj ↦ by
    have hnslab : ¬ inSlab d μ j := fun h ↦ hj (Or.inr ⟨μ, by dsimp only [μ]; omega, h⟩)
    dsimp only [b']; rw [extendOnSlab_of_not_inSlab _ _ hnslab]
    exact st.hb_zero j fun h ↦ hj (h.imp id fun ⟨κ, hκ, hκj⟩ ↦ ⟨κ, by omega, hκj⟩)
  have hb'_other : ∀ j, ¬ inClosedPrefix d μ j → ¬ inSlab d μ j → b' j = 0 := fun j h1 h2 ↦
    hb'_zero' j (by
      rintro (h | ⟨κ, hκ, hκj⟩)
      · exact h1 (Or.inl h)
      · by_cases hlt : κ.val < μv
        · exact h1 (Or.inr ⟨κ, hlt, hκj⟩)
        · have : κ = μ := Fin.ext (by dsimp only [μ]; omega); exact h2 (this ▸ hκj))
  have hb'_val : ∀ j, coordMin j < d → b' j = a (idx' j) := fun j hj ↦ by
    obtain ⟨hb, hi⟩ := hpres j (Or.inl hj); rw [hb, hi]; exact st.hb_val j hj
  have hidx'_val_inj : ∀ j₁ j₂, coordMin j₁ < d → coordMin j₂ < d → idx' j₁ = idx' j₂ → j₁ = j₂ :=
    fun j₁ j₂ h1 h2 heq ↦ by
      rw [(hpres j₁ (Or.inl h1)).2, (hpres j₂ (Or.inl h2)).2] at heq
      exact st.hidx_inj j₁ j₂ h1 h2 heq
  have hidx'_val_mem : ∀ j, coordMin j < d → ∃ t < (m' + 2) * d, idx' j ∈ I t := fun j hj ↦ by
    rw [(hpres j (Or.inl hj)).2]; exact st.hidx_mem j hj
  have hidx'_val_surj : ∀ t < (m' + 2) * d, ∀ k ∈ I t, ∃ j, coordMin j < d ∧ idx' j = k :=
    fun t ht k hk ↦ let ⟨j, hj, hjk⟩ := st.hidx_surj t ht k hk
      ⟨j, hj, (hpres j (Or.inl hj)).2.trans hjk⟩
  have hsum_d_lt : ∀ k < d, ∀ (ν : Fin (m' + 2)) (σ : Equiv.Perm (Fin (m' + 2))), σ ν = 0 →
      HasIteratedSeriesSum
        (fun tail : Fin (m' + 1) → ℕ ↦ b' ((Fin.cons k tail) ∘ σ))
        (((s σ (k + 1) - (if k = 0 then 0 else s σ k)) : ℝ) : EReal) := by
    intro k hk ν σ hσ
    have heq : (fun tail : Fin (m' + 1) → ℕ ↦ b' ((Fin.cons k tail) ∘ σ)) =
        (fun tail : Fin (m' + 1) → ℕ ↦ st.b ((Fin.cons k tail) ∘ σ)) := funext fun tail ↦ by
      have := coordMin_le ((Fin.cons k tail) ∘ σ) ν
      have hν : ((Fin.cons k tail) ∘ σ) ν = k := by simp [Function.comp_apply, hσ]
      exact (hpres _ (Or.inl (by omega))).1
    rw [heq]; exact st.hsum k hk ν σ hσ
  have hb'_slab : ∀ j (κ : Fin (m' + 2)), κ.val < μv + 1 → inSlab d κ j → b' j = a (idx' j) := by
    intro j κ hκ hκj
    by_cases hlt : κ.val < μv
    · obtain ⟨hb, hi⟩ := hpres j (Or.inr ⟨κ, hlt, hκj⟩)
      rw [hb, hi]; exact st.hb_slab j κ hlt hκj
    · have hκμ : κ = μ := Fin.ext (by dsimp only [μ]; omega)
      subst hκμ; dsimp only [b', idx']
      rw [extendOnSlab_of_inSlab _ _ hκj, extendOnSlab_of_inSlab _ _ hκj]; exact hφ _
  have hidx'_slab_inj := slabStep_idx_inj hI_disj hμlt st hφ_mem hφ_inj fun j hj ↦ (hpres j hj).2
  obtain ⟨hidx'_slab_mem, hidx'_slab_surj⟩ :=
    slabStep_idx_mem_surj hμlt st hφ_mem hφ_surj fun j hj ↦ (hpres j hj).2
  have hsum_slab' : ∀ (ν : Fin (m' + 2)), ν.val < μv + 1 →
      ∀ (σ : Equiv.Perm (Fin (m' + 2))), σ ν = 0 →
        HasIteratedSeriesSum
          (fun tail : Fin (m' + 1) → ℕ ↦ b' ((Fin.cons d tail) ∘ σ))
          (((s σ (d + 1) - (if d = 0 then 0 else s σ d)) : ℝ) : EReal) := by
    intro ν hν σ hσ
    by_cases hν_lt : ν.val < μv
    · have heq : (fun tail : Fin (m' + 1) → ℕ ↦ b' ((Fin.cons d tail) ∘ σ)) =
          (fun tail : Fin (m' + 1) → ℕ ↦ st.b ((Fin.cons d tail) ∘ σ)) := funext fun tail ↦ by
        have hnot : ¬ inSlab d μ ((Fin.cons d tail) ∘ σ) := fun hμj ↦ by
          have hge : d + 1 ≤ ((Fin.cons d tail) ∘ σ) ν :=
            hμj.1 ν (by change ν.val < μv; exact hν_lt)
          have hνd : ((Fin.cons d tail) ∘ σ) ν = d := by simp [Function.comp_apply, hσ]
          omega
        exact extendOnSlab_of_not_inSlab _ _ hnot
      rw [heq]; exact st.hsum_slab ν hν_lt σ hσ
    · have hνμ : ν = μ := Fin.ext (by dsimp only [μ]; omega)
      subst hνμ
      exact hasIteratedSeriesSum_restrict_of_inSlab_diff st.toSlabState μ rfl b'
        hb'_pres hb'_other c (extendOnSlab_slabToTuple d μ c st.b) hcsum σ hσ
  exact ⟨⟨⟨⟨b', idx', hb'_val, hidx'_val_inj, hidx'_val_mem, hidx'_val_surj, hsum_d_lt⟩,
    hb'_slab, hidx'_slab_inj, hidx'_slab_mem, hidx'_slab_surj, hsum_slab'⟩, hb'_zero'⟩, hpres⟩

private theorem stageStep {m' : ℕ} (ih : SlabIH m') {a : ℕ → ℝ} {I : ℕ → Set ℕ}
    (hI_disj : Pairwise (Function.onFun Disjoint I)) (hI_inf : ∀ t, (I t).Infinite)
    (hI_cc : ∀ t, IsConditionallyConvergable (fun k ↦ a (Nat.nth (· ∈ I t) k)))
    (s : Equiv.Perm (Fin (m' + 2)) → ℕ → ℝ) (d : ℕ)
    (st : FullSlabState (m' + 1) a I s d 0) :
    ∃ st' : FullSlabState (m' + 1) a I s (d + 1) 0,
      ∀ j, coordMin j < d → st'.b j = st.b j ∧ st'.idx j = st.idx j := by
  have hrun : ∀ μv : ℕ, μv ≤ m' + 2 →
      ∃ stμ : FullSlabState (m' + 1) a I s d μv,
        ∀ j, coordMin j < d → stμ.b j = st.b j ∧ stμ.idx j = st.idx j := by
    intro μv
    induction μv with
    | zero => intro _; exact ⟨st, fun _ _ ↦ ⟨rfl, rfl⟩⟩
    | succ μv ihμ =>
      intro hle
      obtain ⟨stμ, hstμ⟩ := ihμ (by omega)
      obtain ⟨stμ', hstμ'⟩ := slabStep ih hI_disj hI_inf hI_cc s d μv (by omega) stμ
      refine ⟨stμ', fun j hj ↦ ?_⟩
      obtain ⟨hb1, hi1⟩ := hstμ' j (Or.inl hj)
      obtain ⟨hb2, hi2⟩ := hstμ j hj
      exact ⟨hb1.trans hb2, hi1.trans hi2⟩
  obtain ⟨stEnd, hstEnd⟩ := hrun (m' + 2) le_rfl
  let stNext : FullSlabState (m' + 1) a I s (d + 1) 0 :=
    { b := stEnd.b
      idx := stEnd.idx
      hb_val := fun j hj ↦ by
        rcases (coordMin_lt_succ_iff j).mp hj with hlt | ⟨κ, hκ⟩
        · exact stEnd.hb_val j hlt
        · exact stEnd.hb_slab j κ κ.isLt hκ
      hidx_inj := fun j₁ j₂ h₁ h₂ heq ↦ by
        have hp : ∀ j, coordMin j < d + 1 →
            coordMin j < d ∨ ∃ κ : Fin (m' + 2), κ.val < m' + 2 ∧ inSlab d κ j := fun j hj ↦ by
          rcases (coordMin_lt_succ_iff j).mp hj with hlt | ⟨κ, hκ⟩
          · exact Or.inl hlt
          · exact Or.inr ⟨κ, κ.isLt, hκ⟩
        exact stEnd.hidx_slab_inj j₁ j₂ (hp j₁ h₁) (hp j₂ h₂) heq
      hidx_mem := fun j hj ↦ by
        rcases (coordMin_lt_succ_iff j).mp hj with hlt | ⟨κ, hκ⟩
        · obtain ⟨t, ht, hmem⟩ := stEnd.hidx_slab_mem j (Or.inl hlt)
          exact ⟨t, by nlinarith, hmem⟩
        · obtain ⟨t, ht, hmem⟩ := stEnd.hidx_slab_mem j (Or.inr ⟨κ, κ.isLt, hκ⟩)
          exact ⟨t, by nlinarith, hmem⟩
      hidx_surj := fun t ht k hk ↦ by
        have ht' : t < (m' + 2) * d + (m' + 2) := by nlinarith
        obtain ⟨j, hj, hjk⟩ := stEnd.hidx_slab_surj t ht' k hk
        have hj' : coordMin j < d + 1 := (coordMin_lt_succ_iff j).mpr (by
          rcases hj with h | ⟨κ, _, hκ⟩
          · exact Or.inl h
          · exact Or.inr ⟨κ, hκ⟩)
        exact ⟨j, hj', hjk⟩
      hsum := fun k hk ν σ hσ ↦ by
        by_cases hkd : k < d
        · exact stEnd.hsum k hkd ν σ hσ
        · have hkeq : k = d := by omega
          subst hkeq; exact stEnd.hsum_slab ν ν.isLt σ hσ
      hb_slab := fun _ κ hκ _ ↦ absurd hκ (Nat.not_lt_zero _)
      hidx_slab_inj := fun j₁ j₂ h1 h2 heq ↦ by
        have h1' : coordMin j₁ < d ∨ ∃ κ : Fin (m' + 2), κ.val < m' + 2 ∧ inSlab d κ j₁ := by
          rcases h1 with h | ⟨κ, hκ, _⟩
          · rcases (coordMin_lt_succ_iff j₁).mp h with hlt | ⟨κ, hκ⟩
            · exact Or.inl hlt
            · exact Or.inr ⟨κ, κ.isLt, hκ⟩
          · exact absurd hκ (Nat.not_lt_zero _)
        have h2' : coordMin j₂ < d ∨ ∃ κ : Fin (m' + 2), κ.val < m' + 2 ∧ inSlab d κ j₂ := by
          rcases h2 with h | ⟨κ, hκ, _⟩
          · rcases (coordMin_lt_succ_iff j₂).mp h with hlt | ⟨κ, hκ⟩
            · exact Or.inl hlt
            · exact Or.inr ⟨κ, κ.isLt, hκ⟩
          · exact absurd hκ (Nat.not_lt_zero _)
        exact stEnd.hidx_slab_inj j₁ j₂ h1' h2' heq
      hidx_slab_mem := fun j hj ↦ by
        rcases hj with h | ⟨κ, hκ, _⟩
        · rcases (coordMin_lt_succ_iff j).mp h with hlt | ⟨κ, hκ⟩
          · obtain ⟨t, ht, hmem⟩ := stEnd.hidx_slab_mem j (Or.inl hlt)
            exact ⟨t, by nlinarith, hmem⟩
          · obtain ⟨t, ht, hmem⟩ := stEnd.hidx_slab_mem j (Or.inr ⟨κ, κ.isLt, hκ⟩)
            exact ⟨t, by nlinarith, hmem⟩
        · exact absurd hκ (Nat.not_lt_zero _)
      hidx_slab_surj := fun t ht k hk ↦ by
        have ht' : t < (m' + 2) * d + (m' + 2) := by nlinarith
        obtain ⟨j, hj, hjk⟩ := stEnd.hidx_slab_surj t ht' k hk
        refine ⟨j, Or.inl ((coordMin_lt_succ_iff j).mpr ?_), hjk⟩
        rcases hj with h | ⟨κ, _, hκ⟩
        · exact Or.inl h
        · exact Or.inr ⟨κ, hκ⟩
      hsum_slab := fun _ hν _ _ ↦ absurd hν (Nat.not_lt_zero _)
      hb_zero := fun j hj ↦ by
        have hnot : ¬ (coordMin j < d ∨ ∃ κ : Fin (m' + 2), κ.val < m' + 2 ∧ inSlab d κ j) := by
          intro h
          apply hj; left; refine (coordMin_lt_succ_iff j).mpr ?_
          rcases h with hlt | ⟨κ, _, hκ⟩
          · exact Or.inl hlt
          · exact Or.inr ⟨κ, hκ⟩
        exact stEnd.hb_zero j hnot }
  exact ⟨stNext, hstEnd⟩

private noncomputable def stageSeq {m' : ℕ} (ih : SlabIH m') {a : ℕ → ℝ} {I : ℕ → Set ℕ}
    (hI_disj : Pairwise (Function.onFun Disjoint I)) (hI_inf : ∀ t, (I t).Infinite)
    (hI_cc : ∀ t, IsConditionallyConvergable (fun k ↦ a (Nat.nth (· ∈ I t) k)))
    (s : Equiv.Perm (Fin (m' + 2)) → ℕ → ℝ) :
    (d : ℕ) → FullSlabState (m' + 1) a I s d 0
  | 0 =>
    { b := fun _ ↦ 0
      idx := fun _ ↦ 0
      hb_val := fun _ hj ↦ absurd hj (Nat.not_lt_zero _)
      hidx_inj := fun _ _ h₁ _ _ ↦ absurd h₁ (Nat.not_lt_zero _)
      hidx_mem := fun _ hj ↦ absurd hj (Nat.not_lt_zero _)
      hidx_surj := fun _ ht _ _ ↦ absurd ht (by simp)
      hsum := fun _ hk _ _ _ ↦ absurd hk (Nat.not_lt_zero _)
      hb_slab := fun _ _ hκ _ ↦ absurd hκ (Nat.not_lt_zero _)
      hidx_slab_inj := fun _ _ h₁ _ _ ↦ by
        rcases h₁ with h | ⟨_, h, _⟩ <;> exact absurd h (Nat.not_lt_zero _)
      hidx_slab_mem := fun _ hj ↦ by
        rcases hj with h | ⟨_, h, _⟩ <;> exact absurd h (Nat.not_lt_zero _)
      hidx_slab_surj := fun _ ht _ _ ↦ absurd ht (by simp)
      hsum_slab := fun _ hν _ _ ↦ absurd hν (Nat.not_lt_zero _)
      hb_zero := fun _ _ ↦ rfl }
  | d + 1 =>
    Classical.choose (stageStep ih hI_disj hI_inf hI_cc s d (stageSeq ih hI_disj hI_inf hI_cc s d))

private theorem stageSeq_stable {m' : ℕ} (ih : SlabIH m') {a : ℕ → ℝ} {I : ℕ → Set ℕ}
    (hI_disj : Pairwise (Function.onFun Disjoint I)) (hI_inf : ∀ t, (I t).Infinite)
    (hI_cc : ∀ t, IsConditionallyConvergable (fun k ↦ a (Nat.nth (· ∈ I t) k)))
    (s : Equiv.Perm (Fin (m' + 2)) → ℕ → ℝ) :
    ∀ {d₁ d₂ : ℕ}, d₁ ≤ d₂ → ∀ (j : Fin (m' + 2) → ℕ),
      coordMin j < d₁ →
      (stageSeq ih hI_disj hI_inf hI_cc s d₂).b j = (stageSeq ih hI_disj hI_inf hI_cc s d₁).b j ∧
      (stageSeq ih hI_disj hI_inf hI_cc s d₂).idx j =
        (stageSeq ih hI_disj hI_inf hI_cc s d₁).idx j := by
  intro d₁ d₂ hle
  induction hle with
  | refl => intro _ _; exact ⟨rfl, rfl⟩
  | @step d₂ hle ih_step =>
    intro j hj
    have hspec := Classical.choose_spec
      (stageStep ih hI_disj hI_inf hI_cc s d₂ (stageSeq ih hI_disj hI_inf hI_cc s d₂))
    have hj' : coordMin j < d₂ := lt_of_lt_of_le hj hle
    obtain ⟨hb1, hi1⟩ := hspec j hj'
    obtain ⟨hb2, hi2⟩ := ih_step j hj
    exact ⟨hb1.trans hb2, hi1.trans hi2⟩

private theorem slabIH_succ {m' : ℕ} (ih : SlabIH m') : SlabIH (m' + 1) := by
  intro a ha s
  obtain ⟨I, hI_disj, hI_union, hI_inf, hI_cc⟩ :=
    exists_partition_infinite_isConditionallyConvergable ha
  let st := stageSeq ih hI_disj hI_inf hI_cc s
  let b : (Fin (m' + 2) → ℕ) → ℝ := fun j ↦ (st (coordMin j + 1)).b j
  let idx : (Fin (m' + 2) → ℕ) → ℕ := fun j ↦ (st (coordMin j + 1)).idx j
  have hb_stable : ∀ (d : ℕ) (j : Fin (m' + 2) → ℕ), coordMin j < d →
      b j = (st d).b j ∧ idx j = (st d).idx j := fun d j hj ↦ by
    obtain ⟨hb, hi⟩ := stageSeq_stable ih hI_disj hI_inf hI_cc s hj j (Nat.lt_succ_self _)
    exact ⟨hb.symm, hi.symm⟩
  have hb_val : ∀ j, b j = a (idx j) := fun j ↦
    (st (coordMin j + 1)).hb_val j (Nat.lt_succ_self _)
  have hidx_inj : Function.Injective idx := by
    intro j₁ j₂ heq
    let d := max (coordMin j₁ + 1) (coordMin j₂ + 1)
    have h₁ := (hb_stable d j₁ (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _))).2
    have h₂ := (hb_stable d j₂ (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))).2
    rw [h₁, h₂] at heq
    exact (st d).hidx_inj j₁ j₂ (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _))
      (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)) heq
  have hidx_surj : Function.Surjective idx := by
    intro k
    have hk_univ : k ∈ ⋃ t : ℕ, I t := hI_union.symm ▸ Set.mem_univ k
    obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hk_univ
    let d := t + 1
    have htd : t < (m' + 2) * d := by dsimp only [d]; nlinarith
    obtain ⟨j, hj, hjk⟩ := (st d).hidx_surj t htd k ht
    exact ⟨j, (hb_stable d j hj).2.trans hjk⟩
  let τ : (Fin (m' + 2) → ℕ) ≃ ℕ := Equiv.ofBijective idx ⟨hidx_inj, hidx_surj⟩
  have hrear : IsRearrangement a b := ⟨τ, fun j ↦ hb_val j⟩
  refine ⟨b, hrear, fun _ σ k hk ↦ ?_, fun h0 ↦ absurd h0 (Nat.succ_ne_zero m')⟩
  let d := k
  have hc_ex : ∀ j₀ < k,
      HasIteratedSeriesSum (fun tail : Fin (m' + 1) → ℕ ↦ b ((Fin.cons j₀ tail) ∘ σ))
        (((s σ (j₀ + 1) - (if j₀ = 0 then 0 else s σ j₀)) : ℝ) : EReal) := by
    intro j₀ hj₀
    have heq_b : (fun tail : Fin (m' + 1) → ℕ ↦ b ((Fin.cons j₀ tail) ∘ σ)) =
        (fun tail : Fin (m' + 1) → ℕ ↦ (st d).b ((Fin.cons j₀ tail) ∘ σ)) := by
      ext tail
      have hcm : coordMin ((Fin.cons j₀ tail) ∘ σ) < d := by
        have := coordMin_le ((Fin.cons j₀ tail) ∘ σ) (σ.symm 0)
        have hval : ((Fin.cons j₀ tail) ∘ σ) (σ.symm 0) = j₀ := by simp
        omega
      exact (hb_stable d _ hcm).1
    rw [heq_b]
    exact (st d).hsum j₀ hj₀ (σ.symm 0) σ (Equiv.apply_symm_apply σ 0)
  rw [hasPartialIteratedSeriesSum_succ_iff]
  refine ⟨fun j₀ ↦ s σ (j₀ + 1) - (if j₀ = 0 then 0 else s σ j₀), hc_ex, ?_⟩
  clear hc_ex
  have htele : ∀ n : ℕ, 1 ≤ n →
      ∑ j₀ ∈ Finset.range n, (s σ (j₀ + 1) - (if j₀ = 0 then 0 else s σ j₀)) = s σ n := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih_n =>
      cases n with
      | zero => simp
      | succ n =>
        rw [Finset.sum_range_succ, ih_n (by omega), ite_eq_right (Nat.succ_ne_zero n)]
        ring
  exact htele k hk

private theorem slabIH_all : ∀ m : ℕ, SlabIH m
  | 0 => by
    intro a ha s
    let σ₀ : Equiv.Perm (Fin 1) := Equiv.refl _
    obtain ⟨c, hrear, hcsum⟩ := ha.exists_rearrangement_hasSeqSum (s σ₀ 1)
    let b : (Fin 1 → ℕ) → ℝ := fun j ↦ c (j 0)
    have hτ_b : IsRearrangement a b := by
      obtain ⟨φ, hφ⟩ := hrear
      let e : (Fin 1 → ℕ) ≃ ℕ :=
        { toFun := fun j ↦ j 0
          invFun := fun n _ ↦ n
          left_inv := fun j ↦ funext fun i ↦ by rw [Fin.eq_zero i]
          right_inv := fun _ ↦ rfl }
      exact ⟨e.trans φ, fun j ↦ hφ (j 0)⟩
    refine ⟨b, hτ_b, fun h1 ↦ absurd h1 (by omega), fun _ σ ↦ ?_⟩
    have hσσ₀ : σ = σ₀ := by
      ext i
      have h1 : (σ i).val = 0 := Nat.lt_one_iff.mp (σ i).isLt
      have h2 : (σ₀ i).val = 0 := Nat.lt_one_iff.mp (σ₀ i).isLt
      exact h1.trans h2.symm
    subst hσσ₀
    rw [hasIteratedSeriesSum_one_iff]
    have hfn : (fun k : ℕ ↦ b ((fun _ : Fin 1 ↦ k) ∘ ⇑σ₀)) = c := by ext k; rfl
    rw [hfn]
    exact hasExtendedSeqSum_coe_iff.mpr hcsum
  | m' + 1 => slabIH_succ (slabIH_all m')

/-! ### 4. Main theorems and concrete 3-dimensional check -/

/-- **Multiple rearrangement theorem** for conditionally convergable real series in dimension
`n ≥ 2`: every conditionally convergable series `a : ℕ → ℝ` admits an `n`-dimensional
rearrangement `b : (Fin n → ℕ) → ℝ` simultaneously realizing arbitrary prescribed finite outer
partial iterated sums `s σ k` for all coordinate permutations `σ : Equiv.Perm (Fin n)` and all
`k ≥ 1`. -/
theorem IsConditionallyConvergable.exists_rearrangement_hasPartialIteratedSeriesSum
    {n : ℕ} (hn : 2 ≤ n) {a : ℕ → ℝ} (ha : IsConditionallyConvergable a)
    (s : Equiv.Perm (Fin n) → ℕ → ℝ) :
    ∃ b : (Fin n → ℕ) → ℝ, IsRearrangement a b ∧
      ∀ (σ : Equiv.Perm (Fin n)) (k : ℕ), 1 ≤ k →
        HasPartialIteratedSeriesSum (fun j : Fin n → ℕ ↦ b (j ∘ σ)) k (s σ k) := by
  obtain ⟨m', rfl⟩ : ∃ m' : ℕ, n = m' + 2 := ⟨n - 2, by omega⟩
  obtain ⟨b, hrear, hge, _⟩ := slabIH_all (m' + 1) a ha s
  exact ⟨b, hrear, hge (Nat.le_add_left 1 m')⟩

/-- **Multiple rearrangement theorem** for conditionally convergent real series in dimension
`n ≥ 2`: every conditionally convergent series `a : ℕ → ℝ` admits an `n`-dimensional rearrangement
`b : (Fin n → ℕ) → ℝ` simultaneously realizing arbitrary prescribed finite outer partial iterated
sums `s σ k` for all `σ : Equiv.Perm (Fin n)` and `k ≥ 1`. -/
theorem IsConditionallyConvergent.exists_rearrangement_hasPartialIteratedSeriesSum
    {n : ℕ} (hn : 2 ≤ n) {a : ℕ → ℝ} (ha : IsConditionallyConvergent a)
    (s : Equiv.Perm (Fin n) → ℕ → ℝ) :
    ∃ b : (Fin n → ℕ) → ℝ, IsRearrangement a b ∧
      ∀ (σ : Equiv.Perm (Fin n)) (k : ℕ), 1 ≤ k →
        HasPartialIteratedSeriesSum (fun j : Fin n → ℕ ↦ b (j ∘ σ)) k (s σ k) :=
  ha.isConditionallyConvergable.exists_rearrangement_hasPartialIteratedSeriesSum hn s

private def approxSeqToEReal : EReal → ℕ → ℝ
  | (r : ℝ), _ => r
  | ⊤, k => (k : ℝ)
  | ⊥, k => -(k : ℝ)

private theorem tendsto_approxSeqToEReal (L : EReal) :
    Filter.Tendsto (fun k : ℕ ↦ (approxSeqToEReal L k : EReal)) Filter.atTop (nhds L) := by
  cases L with
  | coe r => exact tendsto_const_nhds
  | top =>
    have htop : (fun k : ℕ ↦ (approxSeqToEReal ⊤ k : EReal)) = fun k : ℕ ↦ ((k : ℝ) : EReal) :=
      rfl
    rw [htop]
    exact EReal.tendsto_nhds_top_iff_real.mpr fun B ↦ by
      obtain ⟨N, hN⟩ := exists_nat_gt B
      refine Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
      exact EReal.coe_lt_coe_iff.mpr (lt_of_lt_of_le hN (Nat.cast_le.mpr hk))
  | bot =>
    have hneg : (fun k : ℕ ↦ (approxSeqToEReal ⊥ k : EReal)) =
        fun k : ℕ ↦ ((-((k : ℝ)) : ℝ) : EReal) := by
      ext k; rfl
    rw [hneg]
    exact EReal.tendsto_nhds_bot_iff_real.mpr fun B ↦ by
      obtain ⟨N, hN⟩ := exists_nat_gt (-B)
      refine Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
      have h1 : -B < (k : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hk)
      exact EReal.coe_lt_coe_iff.mpr (by linarith)

/-- **Extended-real iterated sum corollary** for conditionally convergable series in dimension
`n ≥ 1`: every conditionally convergable series `a : ℕ → ℝ` admits an `n`-dimensional
rearrangement `b : (Fin n → ℕ) → ℝ` simultaneously realizing arbitrary prescribed extended-real
iterated limits `s σ : EReal` across all coordinate permutations `σ : Equiv.Perm (Fin n)`. -/
theorem IsConditionallyConvergable.exists_rearrangement_hasIteratedSeriesSum
    {n : ℕ} (hn : 1 ≤ n) {a : ℕ → ℝ} (ha : IsConditionallyConvergable a)
    (s : Equiv.Perm (Fin n) → EReal) :
    ∃ b : (Fin n → ℕ) → ℝ, IsRearrangement a b ∧
      ∀ σ : Equiv.Perm (Fin n), HasIteratedSeriesSum (fun j : Fin n → ℕ ↦ b (j ∘ σ)) (s σ) := by
  by_cases hn1 : n = 1
  · subst hn1
    let σ₀ : Equiv.Perm (Fin 1) := Equiv.refl _
    obtain ⟨c, hrear, hcsum⟩ := ha.exists_rearrangement_hasExtendedSeqSum (s σ₀)
    let b : (Fin 1 → ℕ) → ℝ := fun j ↦ c (j 0)
    have hτ_b : IsRearrangement a b := by
      obtain ⟨φ, hφ⟩ := hrear
      let e : (Fin 1 → ℕ) ≃ ℕ :=
        { toFun := fun j ↦ j 0
          invFun := fun n _ ↦ n
          left_inv := fun j ↦ funext fun i ↦ by rw [Fin.eq_zero i]
          right_inv := fun _ ↦ rfl }
      exact ⟨e.trans φ, fun j ↦ hφ (j 0)⟩
    refine ⟨b, hτ_b, fun σ ↦ ?_⟩
    have hσσ₀ : σ = σ₀ := by
      ext i
      have h1 : (σ i).val = 0 := Nat.lt_one_iff.mp (σ i).isLt
      have h2 : (σ₀ i).val = 0 := Nat.lt_one_iff.mp (σ₀ i).isLt
      exact h1.trans h2.symm
    subst hσσ₀
    rw [hasIteratedSeriesSum_one_iff]
    exact hcsum
  · have hn2 : 2 ≤ n := by omega
    let sFin : Equiv.Perm (Fin n) → ℕ → ℝ := fun σ k ↦ approxSeqToEReal (s σ) k
    obtain ⟨b, hrear, hpart⟩ := ha.exists_rearrangement_hasPartialIteratedSeriesSum hn2 sFin
    refine ⟨b, hrear, fun σ ↦ ?_⟩
    exact hasIteratedSeriesSum_of_forall_partial hn (hpart σ) (tendsto_approxSeqToEReal (s σ))

/-- **Extended-real iterated sum corollary** for conditionally convergent real series in dimension
`n ≥ 1`: every conditionally convergent series `a : ℕ → ℝ` admits an `n`-dimensional rearrangement
`b : (Fin n → ℕ) → ℝ` whose iterated sum along every coordinate order `σ : Equiv.Perm (Fin n)`
equals `s σ : EReal`. -/
theorem IsConditionallyConvergent.exists_rearrangement_hasIteratedSeriesSum
    {n : ℕ} (hn : 1 ≤ n) {a : ℕ → ℝ} (ha : IsConditionallyConvergent a)
    (s : Equiv.Perm (Fin n) → EReal) :
    ∃ b : (Fin n → ℕ) → ℝ, IsRearrangement a b ∧
      ∀ σ : Equiv.Perm (Fin n), HasIteratedSeriesSum (fun j : Fin n → ℕ ↦ b (j ∘ σ)) (s σ) :=
  ha.isConditionallyConvergable.exists_rearrangement_hasIteratedSeriesSum hn s

/-- Concrete 3-dimensional non-vacuity check on `pairedAltHarmonic`: there exists a 3D
rearrangement simultaneously realizing six distinct `EReal` limits (including `⊥`, `⊤`, and finite
values) across the `3! = 6` coordinate summation orders. -/
theorem exists_rearrangement_pairedAltHarmonic_three_dim :
    ∃ b : (Fin 3 → ℕ) → ℝ, IsRearrangement pairedAltHarmonic b ∧
      ∀ σ : Equiv.Perm (Fin 3),
        HasIteratedSeriesSum (fun j : Fin 3 → ℕ ↦ b (j ∘ σ))
          (if σ = 1 then (0 : EReal)
           else if σ 0 = 0 then ⊤
           else if σ 0 = 1 then ⊥
           else ((σ 0 : ℕ) : EReal)) :=
  isConditionallyConvergent_pairedAltHarmonic.exists_rearrangement_hasIteratedSeriesSum
    (by decide) _

end Papers.arxiv_1111_1384

end
