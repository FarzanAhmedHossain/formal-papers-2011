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

/-!
# Slab Geometry and Shifted-Tail Iterated Series Lemmas

Reusable paper-local infrastructure under standard Lean axioms for Grahl and Nevo, *On Riemann's
Theorem About Conditionally Convergent Series* (`arXiv:1111.1384v1`), Section 2: the slab partition
of `ℕ^{m+1}`, the coordinate-permutation bijection `permZeroEquiv`, shifted-head and
arbitrary-coordinate series shifting, and the telescopic expansion proving convergence of truncated
slab prefixes.

## Main declarations

* `inSlab`, `inSlab_def`, `inSlab_iff`, `slabIdx`, `slabToTuple`, `slabToTuple_def`,
  `slabEquivTuple`: disjoint slab decomposition of `Fin (m + 1) → ℕ`.
* `permZeroEquiv`: bijection `{σ : Equiv.Perm (Fin (m + 1)) // σ μ = 0} ≃ Equiv.Perm (Fin m)`.
* `combineFixedFree`, `combineFixedFree_def`, `exists_iteratedSum_combine_shifted_weight`,
  `exists_iteratedSum_combine_shifted`: convergence of shifted sub-slices with fixed and free
  coordinates.
* `hasIteratedSeriesSum_shift_head`, `hasIteratedSeriesSum_of_shift_head`,
  `hasIteratedSeriesSum_eq_sum_lt_add_shift`, `hasIteratedSeriesSum_of_shifted_slices`:
  shifted-tail and telescopic slice decomposition lemmas for `HasIteratedSeriesSum`.

## Source correspondence

* Section 2 (`main.tex`, lines 471–640): slab partition `(d, μ)`, `permZeroEquiv`, and the
  shifted-tail convergence claim.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1111_1384

/-! ### 1. Series shifting, finite sums, and coordinate-shift identities -/

/-- Splitting the `(N + L)`-th ordered partial sum into the finite prefix of length `L` plus the
`N`-th partial sum of the `L`-shifted sequence. -/
theorem seqPartialSum_add_nat (u : ℕ → ℝ) (L N : ℕ) :
    seqPartialSum u (N + L) =
      (∑ k ∈ Finset.range L, u k) + seqPartialSum (fun k ↦ u (k + L)) N := by
  rw [seqPartialSum_def, seqPartialSum_def, Nat.add_comm N L, Finset.sum_range_add]
  refine congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [Nat.add_comm L k]

/-- Shifting a real sequence by `L` indices preserves sequential convergence, adjusting the limit
by the finite prefix sum `∑ k ∈ Finset.range L, u k`. -/
theorem hasSeqSum_shift_iff {u : ℕ → ℝ} {L : ℕ} {T : ℝ} :
    HasSeqSum (fun k ↦ u (k + L)) T ↔ HasSeqSum u (T + ∑ k ∈ Finset.range L, u k) := by
  let B : ℝ := ∑ k ∈ Finset.range L, u k
  rw [hasSeqSum_iff, hasSeqSum_iff]
  constructor
  · intro h
    have hshift : Filter.Tendsto (fun N : ℕ ↦ B + seqPartialSum (fun k ↦ u (k + L)) N)
        Filter.atTop (nhds (T + B)) := by
      simpa only [add_comm B] using h.add_const B
    have hev : (fun N : ℕ ↦ B + seqPartialSum (fun k ↦ u (k + L)) (N - L)) =ᶠ[Filter.atTop]
        seqPartialSum u := by
      filter_upwards [Filter.Ici_mem_atTop L] with M hM
      obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' hM
      rw [Nat.add_sub_cancel, seqPartialSum_add_nat]
    have hsub : Filter.Tendsto (fun M : ℕ ↦ M - L) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun K ↦ ⟨K + L, fun M hM ↦ by omega⟩
    exact (hshift.comp hsub).congr' hev
  · intro h
    have hcomp := h.comp (Filter.tendsto_add_atTop_nat L)
    have hsub : Filter.Tendsto (fun N : ℕ ↦ seqPartialSum u (N + L) - B)
        Filter.atTop (nhds T) := by
      simpa only [Function.comp_apply, B, add_sub_cancel_right] using hcomp.sub_const B
    refine hsub.congr' (Filter.Eventually.of_forall fun N ↦ ?_)
    rw [seqPartialSum_add_nat]; dsimp only [B]; ring

/-- Shifting the outermost index of an `(m + 1)`-fold iterated series by `L` subtracts the first `L`
slice sums from the finite iterated limit. -/
theorem hasIteratedSeriesSum_shift_head {m : ℕ} {f : (Fin (m + 1) → ℕ) → ℝ}
    {L : ℕ} {c : ℕ → ℝ} {S T : ℝ}
    (hc : ∀ y₀ : ℕ,
      HasIteratedSeriesSum (fun tail : Fin m → ℕ ↦ f (Fin.cons y₀ tail)) (c y₀ : EReal))
    (hfull : HasIteratedSeriesSum f (S : EReal))
    (hsplit : S = T + ∑ k ∈ Finset.range L, c k) :
    HasIteratedSeriesSum (fun x : Fin (m + 1) → ℕ ↦ f (Fin.cons (x 0 + L) (Fin.tail x)))
      (T : EReal) := by
  rw [hasIteratedSeriesSum_succ_iff] at hfull ⊢
  obtain ⟨c', hc', hsc'⟩ := hfull
  have hceq : c' = c := funext fun k ↦ EReal.coe_eq_coe_iff.mp ((hc' k).unique (hc k))
  subst hceq
  rw [hasExtendedSeqSum_coe_iff] at hsc'
  refine ⟨fun k ↦ c' (k + L), fun j₀ ↦ ?_, hasExtendedSeqSum_coe_iff.mpr ?_⟩
  · simpa only [Fin.cons_zero, Fin.tail_cons] using hc' (j₀ + L)
  · exact hasSeqSum_shift_iff.mpr (hsplit ▸ hsc')

/-- Reconstructing convergence of an `(m + 1)`-fold iterated series from convergence of its first
`L` outermost slices and convergence of its `L`-shifted tail. -/
theorem hasIteratedSeriesSum_of_shift_head {m : ℕ} {f : (Fin (m + 1) → ℕ) → ℝ}
    {L : ℕ} {c : ℕ → ℝ} {S T : ℝ}
    (hc : ∀ k < L,
      HasIteratedSeriesSum (fun tail : Fin m → ℕ ↦ f (Fin.cons k tail)) (c k : EReal))
    (hshift : HasIteratedSeriesSum
      (fun x : Fin (m + 1) → ℕ ↦ f (Fin.cons (x 0 + L) (Fin.tail x))) (T : EReal))
    (hsplit : S = T + ∑ k ∈ Finset.range L, c k) :
    HasIteratedSeriesSum f (S : EReal) := by
  rw [hasIteratedSeriesSum_succ_iff] at hshift ⊢
  obtain ⟨d, hd, hsd⟩ := hshift
  rw [hasExtendedSeqSum_coe_iff] at hsd
  let c₀ : ℕ → ℝ := fun k ↦ if k < L then c k else d (k - L)
  have hc₀ : ∀ k : ℕ,
      HasIteratedSeriesSum (fun tail : Fin m → ℕ ↦ f (Fin.cons k tail)) (c₀ k : EReal) := by
    intro k
    by_cases hk : k < L
    · simp only [c₀, hk, ↓reduceIte]; exact hc k hk
    · simp only [c₀, hk, ↓reduceIte]
      have hkL : k - L + L = k := Nat.sub_add_cancel (Nat.le_of_not_lt hk)
      simpa only [Fin.cons_zero, Fin.tail_cons, hkL] using hd (k - L)
  have hshift_eq : (fun k ↦ c₀ (k + L)) = d := by
    ext k
    have hk : ¬ k + L < L := by omega
    simp only [c₀, hk, ↓reduceIte, Nat.add_sub_cancel]
  have hprefix : ∑ k ∈ Finset.range L, c₀ k = ∑ k ∈ Finset.range L, c k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [c₀, Finset.mem_range.mp hk, ↓reduceIte]
  refine ⟨c₀, hc₀, hasExtendedSeqSum_coe_iff.mpr ?_⟩
  rw [hsplit]
  have hsh : HasSeqSum (fun k ↦ c₀ (k + L)) T := by simpa only [hshift_eq] using hsd
  simpa only [hprefix] using hasSeqSum_shift_iff.mp hsh

/-- Pointwise finite sum over `k ∈ Finset.range L` of `m`-fold iterated series with finite real
sums converges to the corresponding finite sum of limits. -/
theorem hasIteratedSeriesSum_add_finset_sum_zero {m : ℕ}
    (u : ℕ → (Fin m → ℕ) → ℝ) (L : ℕ) (val : ℕ → ℝ)
    (hval : ∀ k < L, HasIteratedSeriesSum (u k) (val k : EReal)) :
    HasIteratedSeriesSum (fun tail : Fin m → ℕ ↦ ∑ k ∈ Finset.range L, u k tail)
      ((∑ k ∈ Finset.range L, val k : ℝ) : EReal) := by
  induction L with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, EReal.coe_zero]
    exact hasIteratedSeriesSum_zero_const
  | succ L ih =>
    have hprev := ih fun k hk ↦ hval k (Nat.lt_succ_of_lt hk)
    have hlast := hval L (Nat.lt_succ_self L)
    simpa only [Finset.sum_range_succ, EReal.coe_add] using hprev.add_real hlast

/-! ### 2. Slab partition of `Fin n → ℕ` -/

private theorem minCoord_le {n : ℕ} (hn : 0 < n) (j : Fin n → ℕ) (i : Fin n) :
    Finset.univ.inf' ⟨(⟨0, hn⟩ : Fin n), Finset.mem_univ _⟩ j ≤ j i :=
  Finset.inf'_le j (Finset.mem_univ i)

/-- Every tuple `j : Fin n → ℕ` in positive dimension `0 < n` attains its minimum coordinate at
some index `μ : Fin n`. -/
theorem exists_minCoord_idx {n : ℕ} (hn : 0 < n) (j : Fin n → ℕ) :
    ∃ μ : Fin n, j μ = Finset.univ.inf' ⟨(⟨0, hn⟩ : Fin n), Finset.mem_univ _⟩ j := by
  obtain ⟨μ, _, hμ⟩ := Finset.exists_mem_eq_inf' ⟨(⟨0, hn⟩ : Fin n), Finset.mem_univ _⟩ j
  exact ⟨μ, hμ.symm⟩

/-- Membership of `j : Fin n → ℕ` in the `(d, μ)`-slab: its minimum coordinate value is `d`, and
`μ` is the first coordinate index attaining `d` (`d + 1 ≤ j i` for `i < μ` and `d ≤ j i` for
`μ < i`). -/
def inSlab {n : ℕ} (d : ℕ) (μ : Fin n) (j : Fin n → ℕ) : Prop :=
  (∀ i : Fin n, i < μ → d + 1 ≤ j i) ∧ j μ = d ∧ (∀ i : Fin n, μ < i → d ≤ j i)

/-- Unfolding lemma for `inSlab`. -/
theorem inSlab_def {n : ℕ} (d : ℕ) (μ : Fin n) (j : Fin n → ℕ) :
    inSlab d μ j =
      ((∀ i : Fin n, i < μ → d + 1 ≤ j i) ∧ j μ = d ∧ (∀ i : Fin n, μ < i → d ≤ j i)) := rfl

/-- Characterization of slab membership `inSlab d μ j`. -/
@[simp, grind =]
theorem inSlab_iff {n : ℕ} {d : ℕ} {μ : Fin n} {j : Fin n → ℕ} :
    inSlab d μ j ↔
      (∀ i : Fin n, i < μ → d + 1 ≤ j i) ∧ j μ = d ∧ (∀ i : Fin n, μ < i → d ≤ j i) := Iff.rfl

/-- Linearized slab index `n * d + μ` of `j : Fin n → ℕ` (`0 < n`), where `d` is the minimum
coordinate of `j` and `μ` is the least index with `j μ = d`. -/
def slabIdx {n : ℕ} (hn : 0 < n) (j : Fin n → ℕ) : ℕ := by
  classical
  let d := Finset.univ.inf' ⟨(⟨0, hn⟩ : Fin n), Finset.mem_univ _⟩ j
  have hex : ∃ μ : Fin n, j μ = d := exists_minCoord_idx hn j
  exact n * d + (Finset.univ.filter fun μ : Fin n ↦ j μ = d).min'
    (let ⟨μ, hμ⟩ := hex; ⟨μ, Finset.mem_filter.mpr ⟨Finset.mem_univ μ, hμ⟩⟩)

/-- Disjointness of the slab family: each tuple `j : Fin n → ℕ` belongs to at most one `(d, μ)`
slab. -/
theorem inSlab_unique {n : ℕ} {d₁ d₂ : ℕ} {μ₁ μ₂ : Fin n} {j : Fin n → ℕ}
    (h₁ : inSlab d₁ μ₁ j) (h₂ : inSlab d₂ μ₂ j) : d₁ = d₂ ∧ μ₁ = μ₂ := by
  have hd : d₁ = d₂ := by
    have h12 : d₁ ≤ d₂ := by
      rw [← h₂.2.1]
      rcases lt_trichotomy μ₂ μ₁ with hlt | rfl | hgt
      · exact Nat.le_trans (Nat.le_succ d₁) (h₁.1 μ₂ hlt)
      · exact h₁.2.1.ge
      · exact h₁.2.2 μ₂ hgt
    have h21 : d₂ ≤ d₁ := by
      rw [← h₁.2.1]
      rcases lt_trichotomy μ₁ μ₂ with hlt | rfl | hgt
      · exact Nat.le_trans (Nat.le_succ d₂) (h₂.1 μ₁ hlt)
      · exact h₂.2.1.ge
      · exact h₂.2.2 μ₁ hgt
    exact le_antisymm h12 h21
  subst hd
  refine ⟨rfl, ?_⟩
  rcases lt_trichotomy μ₁ μ₂ with hlt | rfl | hgt
  · have := h₂.1 μ₁ hlt; rw [h₁.2.1] at this; omega
  · rfl
  · have := h₁.1 μ₂ hgt; rw [h₂.2.1] at this; omega

/-- Every tuple `j : Fin n → ℕ` (`0 < n`) belongs to the slab encoded by the quotient and
remainder of `slabIdx hn j` modulo `n`. -/
theorem inSlab_slabIdx {n : ℕ} (hn : 0 < n) (j : Fin n → ℕ) :
    inSlab (slabIdx hn j / n) ⟨slabIdx hn j % n, Nat.mod_lt _ hn⟩ j := by
  classical
  let d := Finset.univ.inf' ⟨(⟨0, hn⟩ : Fin n), Finset.mem_univ _⟩ j
  let S : Finset (Fin n) := Finset.univ.filter fun μ : Fin n ↦ j μ = d
  have hSne : S.Nonempty :=
    let ⟨μ, hμ⟩ := exists_minCoord_idx hn j
    ⟨μ, Finset.mem_filter.mpr ⟨Finset.mem_univ μ, hμ⟩⟩
  let μ₀ := S.min' hSne
  have hslab : slabIdx hn j = n * d + μ₀.val := rfl
  have hdiv : slabIdx hn j / n = d := by
    rw [hslab, Nat.mul_add_div hn, Nat.div_eq_of_lt μ₀.isLt, Nat.add_zero]
  have hmod : slabIdx hn j % n = μ₀.val := by
    rw [hslab, Nat.mul_add_mod, Nat.mod_eq_of_lt μ₀.isLt]
  have hμ_eq : (⟨slabIdx hn j % n, Nat.mod_lt _ hn⟩ : Fin n) = μ₀ := Fin.ext hmod
  rw [hdiv, hμ_eq]
  refine ⟨fun i hi ↦ ?_, (Finset.mem_filter.mp (S.min'_mem hSne)).2,
    fun i _ ↦ minCoord_le hn j i⟩
  have hge : d ≤ j i := minCoord_le hn j i
  have hne : j i ≠ d := fun heq ↦
    not_lt_of_ge (S.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩)) hi
  omega

/-- Parameterization of the `(d, μ)`-slab in `Fin (m + 1) → ℕ` by unconstrained tail coordinates
`tail : Fin m → ℕ`, inserting `d` at `μ` and shifting earlier coordinates by `d + 1` and later
coordinates by `d`. -/
def slabToTuple {m : ℕ} (d : ℕ) (μ : Fin (m + 1)) (tail : Fin m → ℕ) : Fin (m + 1) → ℕ :=
  μ.insertNth d fun i ↦ tail i + if i.castSucc < μ then d + 1 else d

/-- Unfolding lemma for `slabToTuple`. -/
theorem slabToTuple_def {m : ℕ} (d : ℕ) (μ : Fin (m + 1)) (tail : Fin m → ℕ) :
    slabToTuple d μ tail =
      μ.insertNth d fun i ↦ tail i + if i.castSucc < μ then d + 1 else d := rfl

/-- Evaluating `slabToTuple d μ tail` at `μ` yields `d`. -/
@[simp]
theorem slabToTuple_apply_self {m : ℕ} (d : ℕ) (μ : Fin (m + 1)) (tail : Fin m → ℕ) :
    slabToTuple d μ tail μ = d := by
  simp [slabToTuple]

/-- Evaluating `slabToTuple d μ tail` at `μ.succAbove i` yields `tail i` shifted by `d + 1` for
`i.castSucc < μ` and by `d` otherwise. -/
@[simp]
theorem slabToTuple_apply_succAbove {m : ℕ} (d : ℕ) (μ : Fin (m + 1)) (tail : Fin m → ℕ)
    (i : Fin m) :
    slabToTuple d μ tail (μ.succAbove i) = tail i + if i.castSucc < μ then d + 1 else d := by
  simp [slabToTuple]

/-- Every tuple produced by `slabToTuple d μ tail` lies in `inSlab d μ`. -/
theorem slabToTuple_mem {m : ℕ} (d : ℕ) (μ : Fin (m + 1)) (tail : Fin m → ℕ) :
    inSlab d μ (slabToTuple d μ tail) := by
  refine ⟨fun i hi ↦ ?_, ?_, fun i hi ↦ ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k : Fin m, μ.succAbove k = i := by
      rcases Fin.eq_self_or_eq_succAbove μ i with rfl | ⟨k, hk⟩
      · exact absurd hi (lt_irrefl _)
      · exact ⟨k, hk.symm⟩
    have hk : k.castSucc < μ := (Fin.succAbove_lt_iff_castSucc_lt μ k).mp hi
    dsimp only [slabToTuple]
    rw [Fin.insertNth_apply_succAbove, ite_eq_left hk]
    omega
  · simp [slabToTuple]
  · obtain ⟨k, rfl⟩ : ∃ k : Fin m, μ.succAbove k = i := by
      rcases Fin.eq_self_or_eq_succAbove μ i with rfl | ⟨k, hk⟩
      · exact absurd hi (lt_irrefl _)
      · exact ⟨k, hk.symm⟩
    have hnot : ¬ k.castSucc < μ := by
      intro hlt
      exact absurd ((Fin.succAbove_lt_iff_castSucc_lt μ k).mpr hlt) (not_lt.mpr hi.le)
    dsimp only [slabToTuple]
    rw [Fin.insertNth_apply_succAbove, ite_eq_right hnot]
    omega

/-- Equivalence partitioning `Fin (m + 1) → ℕ` into countably many slabs `(Σ _ : ℕ, Fin m → ℕ)`
indexed by `t = (m + 1) * d + μ` and tail coordinates `Fin m → ℕ`. -/
def slabEquivTuple {m : ℕ} : (Σ _ : ℕ, (Fin m → ℕ)) ≃ (Fin (m + 1) → ℕ) where
  toFun p := slabToTuple (p.1 / (m + 1)) ⟨p.1 % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ p.2
  invFun j :=
    let t := slabIdx (Nat.succ_pos m) j
    let d := t / (m + 1)
    let μ : Fin (m + 1) := ⟨t % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩
    ⟨t, fun i ↦ j (μ.succAbove i) - (if i.castSucc < μ then d + 1 else d)⟩
  left_inv p := by
    rcases p with ⟨t, tail⟩
    let d := t / (m + 1)
    let μ : Fin (m + 1) := ⟨t % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩
    have hmem : inSlab d μ (slabToTuple d μ tail) := slabToTuple_mem d μ tail
    have hmem' := inSlab_slabIdx (Nat.succ_pos m) (slabToTuple d μ tail)
    obtain ⟨hd, hμ⟩ := inSlab_unique hmem' hmem
    have ht : slabIdx (Nat.succ_pos m) (slabToTuple d μ tail) = t := by
      have h1 := Nat.div_add_mod (slabIdx (Nat.succ_pos m) (slabToTuple d μ tail)) (m + 1)
      have h2 := Nat.div_add_mod t (m + 1)
      have hdv : slabIdx (Nat.succ_pos m) (slabToTuple d μ tail) / (m + 1) = d := hd
      have hmd : slabIdx (Nat.succ_pos m) (slabToTuple d μ tail) % (m + 1) = μ.val :=
        congrArg Fin.val hμ
      change _ = t / (m + 1) at hdv
      change _ = t % (m + 1) at hmd
      rw [← h1, ← h2, hdv, hmd]
    refine Sigma.ext ht ?_
    rw [heq_iff_eq]
    ext i
    dsimp only
    rw [ht]
    change slabToTuple d μ tail (μ.succAbove i) - (if i.castSucc < μ then d + 1 else d) = tail i
    dsimp only [slabToTuple]
    rw [Fin.insertNth_apply_succAbove]
    exact Nat.add_sub_cancel _ _
  right_inv j := by
    let t := slabIdx (Nat.succ_pos m) j
    let d := t / (m + 1)
    let μ : Fin (m + 1) := ⟨t % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩
    have hmem := inSlab_slabIdx (Nat.succ_pos m) j
    dsimp only [slabToTuple]
    ext k
    rcases Fin.eq_self_or_eq_succAbove μ k with rfl | ⟨i, rfl⟩
    · rw [Fin.insertNth_apply_same]; exact hmem.2.1.symm
    · rw [Fin.insertNth_apply_succAbove]
      by_cases hi : i.castSucc < μ
      · have hlt : μ.succAbove i < μ := (Fin.succAbove_lt_iff_castSucc_lt μ i).mpr hi
        rw [ite_eq_left hi]
        exact Nat.sub_add_cancel (hmem.1 (μ.succAbove i) hlt)
      · have hgt : μ < μ.succAbove i := by
          rcases lt_trichotomy μ (μ.succAbove i) with h | h | h
          · exact h
          · exact absurd h.symm (Fin.succAbove_ne μ i)
          · exact absurd ((Fin.succAbove_lt_iff_castSucc_lt μ i).mp h) hi
        rw [ite_eq_right hi]
        exact Nat.sub_add_cancel (hmem.2.2 (μ.succAbove i) hgt)

/-- The linearized slab index of `slabToTuple d μ tail` is `(m + 1) * d + μ.val`. -/
theorem slabIdx_slabToTuple {m : ℕ} (d : ℕ) (μ : Fin (m + 1)) (tail : Fin m → ℕ) :
    slabIdx (Nat.succ_pos m) (slabToTuple d μ tail) = (m + 1) * d + μ.val := by
  have hmem := slabToTuple_mem d μ tail
  have hmem' := inSlab_slabIdx (Nat.succ_pos m) (slabToTuple d μ tail)
  obtain ⟨hd, hμ⟩ := inSlab_unique hmem' hmem
  have hdiv := Nat.div_add_mod (slabIdx (Nat.succ_pos m) (slabToTuple d μ tail)) (m + 1)
  have hmd : slabIdx (Nat.succ_pos m) (slabToTuple d μ tail) % (m + 1) = μ.val :=
    congrArg Fin.val hμ
  rw [hd, hmd] at hdiv
  exact hdiv.symm

/-- Upper bound on `slabIdx` from a single coordinate equality `j κ = v`. -/
theorem slabIdx_le_of_eq {m : ℕ} {j : Fin (m + 1) → ℕ} {v : ℕ} {κ : Fin (m + 1)}
    (hj : j κ = v) :
    slabIdx (Nat.succ_pos m) j ≤ (m + 1) * v + κ.val := by
  have hmem := inSlab_slabIdx (Nat.succ_pos m) j
  let s := slabIdx (Nat.succ_pos m) j
  let d := s / (m + 1)
  let μ : Fin (m + 1) := ⟨s % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩
  have hdm : s = (m + 1) * d + μ.val := (Nat.div_add_mod s (m + 1)).symm
  change s ≤ (m + 1) * v + κ.val
  rw [hdm]
  rcases lt_trichotomy κ μ with hlt | rfl | hgt
  · have hle : d + 1 ≤ v := hj ▸ hmem.1 κ hlt
    have hμlt : μ.val < m + 1 := μ.isLt
    nlinarith
  · have hdv : d = v := (hmem.2.1.symm.trans hj)
    rw [hdv]
  · have hle : d ≤ v := hj ▸ hmem.2.2 κ hgt
    have hκμ : μ.val < κ.val := hgt
    have hμlt : μ.val < m + 1 := μ.isLt
    nlinarith

/-- Strict upper bound `slabIdx _ j < (m + 1) * d + μ.val` whenever coordinate `κ` satisfies
`j κ = v` with `v < d + 1` (for `κ < μ`) or `v < d` (for `μ ≤ κ`). -/
theorem slabIdx_lt_of_eq_lt {m : ℕ} {j : Fin (m + 1) → ℕ} {v d : ℕ}
    {κ μ : Fin (m + 1)} (hj : j κ = v) (hμ : v < d + if κ < μ then 1 else 0) :
    slabIdx (Nat.succ_pos m) j < (m + 1) * d + μ.val := by
  have hle := slabIdx_le_of_eq hj
  have hκlt := κ.isLt; have hμlt := μ.isLt
  by_cases hκμ : κ < μ
  · rw [ite_eq_left hκμ] at hμ
    have hκv : κ.val < μ.val := hκμ
    nlinarith
  · rw [ite_eq_right hκμ] at hμ
    nlinarith

/-! ### 3. Permutation identification for `σ μ = 0` and shifted-tail lemmas -/

/-- Equivalence identifying permutations `σ : Equiv.Perm (Fin (m + 1))` satisfying `σ μ = 0` with
permutations of the remaining `m` coordinates `Equiv.Perm (Fin m)`. -/
def permZeroEquiv {m : ℕ} (μ : Fin (m + 1)) :
    {σ : Equiv.Perm (Fin (m + 1)) // σ μ = 0} ≃ Equiv.Perm (Fin m) where
  toFun σ :=
    { toFun := fun j ↦ (σ.1 (μ.succAbove j)).pred (by
        intro h0
        exact Fin.succAbove_ne μ j (σ.1.injective (h0.trans σ.2.symm)))
      invFun := fun k ↦ (finSuccEquiv' μ (σ.1.symm k.succ)).get (by
        rw [Option.isSome_iff_ne_none, ne_eq, finSuccEquiv'_eq_none]
        intro heq
        have h1 : σ.1 (σ.1.symm k.succ) = k.succ := Equiv.apply_symm_apply σ.1 k.succ
        rw [← heq] at h1
        exact Fin.succ_ne_zero k (h1.symm.trans σ.2))
      left_inv := fun j ↦ by
        simp only [Fin.succ_pred, Equiv.symm_apply_apply, finSuccEquiv'_succAbove,
          Option.get_some]
      right_inv := fun k ↦ by
        have hne : μ ≠ σ.1.symm k.succ := by
          intro heq
          have h1 : σ.1 (σ.1.symm k.succ) = k.succ := Equiv.apply_symm_apply σ.1 k.succ
          rw [← heq] at h1
          exact Fin.succ_ne_zero k (h1.symm.trans σ.2)
        obtain ⟨j, hj⟩ := (Fin.eq_self_or_eq_succAbove μ (σ.1.symm k.succ)).resolve_left
          (Ne.symm hne)
        have hσj : σ.1 (μ.succAbove j) = k.succ := by rw [← hj, Equiv.apply_symm_apply]
        have hopt : finSuccEquiv' μ (σ.1.symm k.succ) = some j := by
          rw [hj, finSuccEquiv'_succAbove]
        let f : Fin m → Fin m := fun j' ↦ (σ.1 (μ.succAbove j')).pred (by
          intro h0
          exact Fin.succAbove_ne μ j' (σ.1.injective (h0.trans σ.2.symm)))
        let x : Fin m := (finSuccEquiv' μ (σ.1.symm k.succ)).get (by
          rw [Option.isSome_iff_ne_none, ne_eq, finSuccEquiv'_eq_none]; exact hne)
        have hx : x = j := by
          have : some x = some j := by
            simpa only [x, Option.some_get] using hopt
          exact Option.some.inj this
        change f x = k
        rw [hx]
        apply Fin.succ_injective
        simp only [f, Fin.succ_pred, hσj] }
  invFun τ :=
    ⟨{ toFun := fun i ↦ (finSuccEquiv' μ i).elim 0 (fun j ↦ (τ j).succ)
       invFun := fun k ↦ Fin.cases μ (fun r ↦ μ.succAbove (τ.symm r)) k
       left_inv := fun i ↦ by
         rcases Fin.eq_self_or_eq_succAbove μ i with rfl | ⟨j, rfl⟩
         · simp
         · simp
       right_inv := fun k ↦ by
         cases k using Fin.cases with
         | zero => simp
         | succ r => simp }, by simp⟩
  left_inv σ := by
    apply Subtype.ext
    ext i
    rcases Fin.eq_self_or_eq_succAbove μ i with rfl | ⟨j, rfl⟩
    · simp [σ.2]
    · simp
  right_inv τ := by
    ext j
    simp

/-- Successor of `permZeroEquiv μ σ j` recovers `σ (μ.succAbove j)`. -/
theorem permZeroEquiv_apply_succAbove {m : ℕ} {μ : Fin (m + 1)}
    (σ : {σ : Equiv.Perm (Fin (m + 1)) // σ μ = 0}) (j : Fin m) :
    ((permZeroEquiv μ σ j).succ : Fin (m + 1)) = σ.1 (μ.succAbove j) := by
  simp [permZeroEquiv]

/-- Rewriting a shifted `(Fin.cons d …) ∘ σ` slice (with `σ μ = 0`) as `slabToTuple d μ` applied
to the `permZeroEquiv μ σ`-permuted tail coordinates. -/
theorem slabToTuple_comp_sigma {m : ℕ} (d : ℕ) {μ : Fin (m + 1)}
    (σ : {σ : Equiv.Perm (Fin (m + 1)) // σ μ = 0}) (y : Fin m → ℕ) :
    ((Fin.cons d fun r : Fin m ↦
        y r + (if (σ.1.symm r.succ) < μ then d + 1 else d)) ∘ σ.1) =
      slabToTuple d μ (fun j : Fin m ↦ y (permZeroEquiv μ σ j)) := by
  ext i
  rcases Fin.eq_self_or_eq_succAbove μ i with rfl | ⟨j, rfl⟩
  · simp [σ.2, slabToTuple]
  · have hσ : σ.1 (μ.succAbove j) = (permZeroEquiv μ σ j).succ :=
      (permZeroEquiv_apply_succAbove σ j).symm
    have hsymm : σ.1.symm (permZeroEquiv μ σ j).succ = μ.succAbove j := by
      rw [← hσ, Equiv.symm_apply_apply]
    simp only [Function.comp_apply, hσ, Fin.cons_succ, hsymm, slabToTuple,
      Fin.insertNth_apply_succAbove]
    have hiff : μ.succAbove j < μ ↔ j.castSucc < μ := Fin.succAbove_lt_iff_castSucc_lt μ j
    by_cases hj : j.castSucc < μ
    · rw [ite_eq_left (hiff.mpr hj), ite_eq_left hj]
    · rw [ite_eq_right (mt hiff.mp hj), ite_eq_right hj]

private theorem exists_perm_split {m : ℕ} (S : Finset (Fin (m + 1))) (k₀ : Fin (m + 1))
    (hk₀ : k₀ ∈ S) {p : ℕ} (hp : S.card + p = m + 1) (order : Fin p ↪ Fin (m + 1))
    (hdisj : ∀ r : Fin p, order r ∉ S) :
    ∃ π : Equiv.Perm (Fin (m + 1)),
      π k₀ = 0 ∧
      (∀ i ∈ S, (π i).val < S.card) ∧
      ∀ r : Fin p, π (order r) = ⟨S.card + r.val, by omega⟩ := by
  classical
  let S' := S.erase k₀
  have hS_pos : 0 < S.card := Finset.card_pos.mpr ⟨k₀, hk₀⟩
  have hS'_card : S'.card = S.card - 1 := Finset.card_erase_of_mem hk₀
  let eS' := S'.equivFin
  let P := Finset.univ.filter (· ∉ S)
  have hP_card : P.card = p := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (m + 1))))
      (p := (· ∈ S))
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_univ,
      Fintype.card_fin] at hsum
    change S.card + P.card = m + 1 at hsum
    omega
  have himg_order : Finset.univ.image (fun r : Fin p ↦ order r) = P := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdisj r⟩
    · rw [Finset.card_image_of_injective _ order.injective, Finset.card_univ, Fintype.card_fin,
        hP_card]
  have hsurj_order : ∀ i ∉ S, ∃ r : Fin p, order r = i := fun i hi ↦ by
    have hiP : i ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    rw [← himg_order] at hiP
    obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hiP
    exact ⟨r, hr⟩
  let eOrder : Fin p ≃ {i : Fin (m + 1) // i ∉ S} :=
    Equiv.ofBijective (fun r ↦ ⟨order r, hdisj r⟩)
      ⟨fun r₁ r₂ heq ↦ order.injective (congrArg Subtype.val heq),
       fun ⟨i, hi⟩ ↦ let ⟨r, hr⟩ := hsurj_order i hi; ⟨r, Subtype.ext hr⟩⟩
  let toFun : Fin (m + 1) → Fin (m + 1) := fun i ↦
    if hi0 : i = k₀ then 0
    else if hiS : i ∈ S then
      ⟨1 + (eS' ⟨i, Finset.mem_erase.mpr ⟨hi0, hiS⟩⟩).val, by
        have := (eS' ⟨i, Finset.mem_erase.mpr ⟨hi0, hiS⟩⟩).isLt; omega⟩
    else
      ⟨S.card + (eOrder.symm ⟨i, hiS⟩).val, by
        have := (eOrder.symm ⟨i, hiS⟩).isLt; omega⟩
  let invFun : Fin (m + 1) → Fin (m + 1) := fun k ↦
    if hk0 : k.val = 0 then k₀
    else if hkS : k.val < S.card then
      (eS'.symm ⟨k.val - 1, by omega⟩).1
    else
      order ⟨k.val - S.card, by omega⟩
  let π : Equiv.Perm (Fin (m + 1)) :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun i ↦ by
        dsimp only [toFun, invFun]
        by_cases hi0 : i = k₀
        · subst hi0; simp
        · by_cases hiS : i ∈ S
          · have hne0 : 1 + (eS' ⟨i, Finset.mem_erase.mpr ⟨hi0, hiS⟩⟩).val ≠ 0 := by omega
            have hlt : 1 + (eS' ⟨i, Finset.mem_erase.mpr ⟨hi0, hiS⟩⟩).val < S.card := by
              have := (eS' ⟨i, Finset.mem_erase.mpr ⟨hi0, hiS⟩⟩).isLt; omega
            rw [dite_eq_right hi0, dite_eq_left hiS]
            simp only [dite_eq_right hne0, dite_eq_left hlt]
            have hsub : (⟨1 + (eS' ⟨i, Finset.mem_erase.mpr ⟨hi0, hiS⟩⟩).val - 1,
                by omega⟩ : Fin S'.card) = eS' ⟨i, Finset.mem_erase.mpr ⟨hi0, hiS⟩⟩ :=
              Fin.ext (by simp)
            rw [hsub, Equiv.symm_apply_apply]
          · have hne0 : S.card + (eOrder.symm ⟨i, hiS⟩).val ≠ 0 := by omega
            have hnlt : ¬ S.card + (eOrder.symm ⟨i, hiS⟩).val < S.card := by omega
            rw [dite_eq_right hi0, dite_eq_right hiS]
            simp only [dite_eq_right hne0, dite_eq_right hnlt]
            have hfin : (⟨S.card + (eOrder.symm ⟨i, hiS⟩).val - S.card, by omega⟩ : Fin p) =
                eOrder.symm ⟨i, hiS⟩ := Fin.ext (by simp)
            rw [hfin]
            exact congrArg Subtype.val (eOrder.apply_symm_apply ⟨i, hiS⟩)
      right_inv := fun k ↦ by
        dsimp only [toFun, invFun]
        by_cases hk0 : k.val = 0
        · rw [dite_eq_left hk0, dite_eq_left rfl]; exact Fin.ext hk0.symm
        · by_cases hkS : k.val < S.card
          · rw [dite_eq_right hk0, dite_eq_left hkS]
            let x := eS'.symm ⟨k.val - 1, by omega⟩
            have hx0 : x.1 ≠ k₀ := (Finset.mem_erase.mp x.2).1
            have hxS : x.1 ∈ S := (Finset.mem_erase.mp x.2).2
            rw [dite_eq_right hx0, dite_eq_left hxS]
            ext; dsimp only [x]
            simp [Equiv.apply_symm_apply]; omega
          · rw [dite_eq_right hk0, dite_eq_right hkS]
            let r : Fin p := ⟨k.val - S.card, by omega⟩
            have hrS : order r ∉ S := hdisj r
            have hr0 : order r ≠ k₀ := fun heq ↦ hrS (heq ▸ hk₀)
            rw [dite_eq_right hr0, dite_eq_right hrS]
            have hinv : eOrder.symm ⟨order r, hrS⟩ = r := eOrder.symm_apply_apply r
            ext; simp [hinv, r]; omega }
  refine ⟨π, ?_, ?_, ?_⟩
  · change toFun k₀ = 0; simp [toFun]
  · intro i hiS
    change (toFun i).val < S.card
    dsimp only [toFun]
    by_cases hi0 : i = k₀
    · rw [dite_eq_left hi0]; simpa using hS_pos
    · rw [dite_eq_right hi0, dite_eq_left hiS]
      have := (eS' ⟨i, Finset.mem_erase.mpr ⟨hi0, hiS⟩⟩).isLt
      simp; omega
  · intro r
    have hrS : order r ∉ S := hdisj r
    have hr0 : order r ≠ k₀ := fun heq ↦ hrS (heq ▸ hk₀)
    change toFun (order r) = ⟨S.card + r.val, _⟩
    dsimp only [toFun]
    rw [dite_eq_right hr0, dite_eq_right hrS]
    have hinv : eOrder.symm ⟨order r, hrS⟩ = r := eOrder.symm_apply_apply r
    ext; simp [hinv]

/-- Combines fixed coordinate values `vals` on `S : Finset (Fin n)` with free coordinates
`y : Fin p → ℕ` placed along `order : Fin p ↪ Fin n` outside `S` (defaulting to `0` elsewhere). -/
def combineFixedFree {n p : ℕ} (S : Finset (Fin n)) (vals : Fin n → ℕ)
    (order : Fin p ↪ Fin n) (y : Fin p → ℕ) : Fin n → ℕ := fun i ↦
  if i ∈ S then vals i
  else if h : ∃ r : Fin p, order r = i then y (Classical.choose h)
  else 0

/-- Unfolding lemma for `combineFixedFree`. -/
theorem combineFixedFree_def {n p : ℕ} (S : Finset (Fin n)) (vals : Fin n → ℕ)
    (order : Fin p ↪ Fin n) (y : Fin p → ℕ) (i : Fin n) :
    combineFixedFree S vals order y i =
      if i ∈ S then vals i
      else if h : ∃ r : Fin p, order r = i then y (Classical.choose h)
      else 0 := rfl

/-- On `i ∈ S`, `combineFixedFree S vals order y i` evaluates to `vals i`. -/
theorem combineFixedFree_mem {n p : ℕ} {S : Finset (Fin n)} (vals : Fin n → ℕ)
    (order : Fin p ↪ Fin n) (y : Fin p → ℕ) {i : Fin n} (hi : i ∈ S) :
    combineFixedFree S vals order y i = vals i := by
  simp [combineFixedFree, hi]

/-- At `order r` (when `order` avoids `S`), `combineFixedFree S vals order y` evaluates to
`y r`. -/
theorem combineFixedFree_order {n p : ℕ} {S : Finset (Fin n)} (vals : Fin n → ℕ)
    (order : Fin p ↪ Fin n) (hdisj : ∀ r : Fin p, order r ∉ S) (y : Fin p → ℕ) (r : Fin p) :
    combineFixedFree S vals order y (order r) = y r := by
  classical
  dsimp only [combineFixedFree]
  rw [ite_eq_right (hdisj r), dite_eq_left ⟨r, rfl⟩]
  exact congrArg y (order.injective (Classical.choose_spec (⟨r, rfl⟩ : ∃ r', order r' = order r)))

private theorem combineFixedFree_insert {n p : ℕ} {S : Finset (Fin n)} (vals : Fin n → ℕ)
    {order : Fin (p + 1) ↪ Fin n} (hdisj : ∀ r : Fin (p + 1), order r ∉ S)
    (r₀ : Fin (p + 1)) (k₀ : ℕ) (y : Fin p → ℕ) :
    combineFixedFree S vals order (Fin.insertNth r₀ k₀ y) =
      combineFixedFree (insert (order r₀) S) (Function.update vals (order r₀) k₀)
        ⟨fun r : Fin p ↦ order (r₀.succAbove r),
          fun _ _ heq ↦ Fin.succAbove_right_injective (order.injective heq)⟩ y := by
  classical
  let order' : Fin p ↪ Fin n :=
    ⟨fun r : Fin p ↦ order (r₀.succAbove r),
      fun _ _ heq ↦ Fin.succAbove_right_injective (order.injective heq)⟩
  have hdisj' : ∀ q : Fin p, order' q ∉ insert (order r₀) S := fun q hq ↦ by
    rcases Finset.mem_insert.mp hq with heq | hqS
    · exact Fin.succAbove_ne r₀ q (order.injective heq)
    · exact hdisj (r₀.succAbove q) hqS
  ext i
  by_cases hi0 : i = order r₀
  · subst hi0
    rw [combineFixedFree_order vals order hdisj (Fin.insertNth r₀ k₀ y) r₀,
      combineFixedFree_mem _ _ _ (Finset.mem_insert_self _ _)]
    simp
  · by_cases hiS : i ∈ S
    · have hiS' : i ∈ insert (order r₀) S := Finset.mem_insert_of_mem hiS
      rw [combineFixedFree_mem vals order (Fin.insertNth r₀ k₀ y) hiS,
        combineFixedFree_mem _ _ y hiS', Function.update_of_ne hi0]
    · by_cases hex : ∃ r : Fin p, order' r = i
      · obtain ⟨r, rfl⟩ := hex
        have h1 : combineFixedFree S vals order (Fin.insertNth r₀ k₀ y) (order' r) = y r := by
          change combineFixedFree S vals order (Fin.insertNth r₀ k₀ y) (order (r₀.succAbove r)) =
            y r
          rw [combineFixedFree_order vals order hdisj (Fin.insertNth r₀ k₀ y) (r₀.succAbove r),
            Fin.insertNth_apply_succAbove]
        rw [h1]
        exact (combineFixedFree_order (Function.update vals (order r₀) k₀) order' hdisj' y r).symm
      · dsimp only [combineFixedFree]
        have hiS' : i ∉ insert (order r₀) S := by
          simp only [Finset.mem_insert, not_or]; exact ⟨hi0, hiS⟩
        have hex0 : ¬ ∃ r : Fin (p + 1), order r = i := by
          rintro ⟨r, rfl⟩
          rcases Fin.eq_self_or_eq_succAbove r₀ r with rfl | ⟨q, rfl⟩
          · exact hi0 rfl
          · exact hex ⟨q, rfl⟩
        have hex' : ¬ ∃ r : Fin p, (⟨fun r : Fin p ↦ order (r₀.succAbove r),
            fun _ _ heq ↦ Fin.succAbove_right_injective (order.injective heq)⟩ :
            Fin p ↪ Fin n) r = i :=
          hex
        rw [ite_eq_right hiS, ite_eq_right hiS', dite_eq_right hex0]
        rw [dite_eq_right hex']

private theorem exists_iteratedSum_of_tail_perm_aux {m : ℕ} (b : (Fin (m + 1) → ℕ) → ℝ)
    (π : Equiv.Perm (Fin (m + 1))) (v : ℕ)
    (hπ : ∃ C : ℝ, HasIteratedSeriesSum (fun tail : Fin m → ℕ ↦
      b ((Fin.cons v tail) ∘ π)) (C : EReal)) :
    ∀ (k q : ℕ) (hq : q ≤ m) (hk : m - q = k) (prefixVals : Fin (m - q) → ℕ), ∃ C : ℝ,
      HasIteratedSeriesSum (fun y : Fin q → ℕ ↦
        b ((Fin.cons v (fun i : Fin m ↦
          if hi : i.val < m - q then prefixVals ⟨i.val, hi⟩
          else y ⟨i.val - (m - q), by omega⟩)) ∘ π)) (C : EReal) := by
  intro k
  induction k with
  | zero =>
    intro q hq hk prefixVals
    obtain ⟨C, hC⟩ := hπ
    refine ⟨C, ?_⟩
    have hqm : q = m := by omega
    subst hqm
    have heq : (fun y : Fin q → ℕ ↦
        b ((Fin.cons v (fun i : Fin q ↦
          if hi : i.val < q - q then prefixVals ⟨i.val, hi⟩
          else y ⟨i.val - (q - q), by omega⟩)) ∘ π)) =
        (fun tail : Fin q → ℕ ↦ b ((Fin.cons v tail) ∘ π)) := by
      ext y
      congr 2
      ext i
      cases i using Fin.cases with
      | zero => simp
      | succ j =>
        simp only [Fin.cons_succ]
        have hnot : ¬ j.val < q - q := by omega
        rw [dite_eq_right hnot]
        congr 1; ext; simp
    simpa only [heq] using hC
  | succ k ih =>
    intro q hq hk prefixVals
    have hq1 : q + 1 ≤ m := by omega
    have hk' : m - (q + 1) = k := by omega
    let prefixVals' : Fin (m - (q + 1)) → ℕ := fun i ↦ prefixVals ⟨i.val, by omega⟩
    obtain ⟨C, hC⟩ := ih (q + 1) hq1 hk' prefixVals'
    rw [hasIteratedSeriesSum_succ_iff] at hC
    obtain ⟨c, hc, _⟩ := hC
    let k₀ : ℕ := prefixVals ⟨m - (q + 1), by omega⟩
    refine ⟨c k₀, ?_⟩
    have heq : (fun y : Fin q → ℕ ↦
        b ((Fin.cons v (fun i : Fin m ↦
          if hi : i.val < m - q then prefixVals ⟨i.val, hi⟩
          else y ⟨i.val - (m - q), by omega⟩)) ∘ π)) =
        (fun y : Fin q → ℕ ↦
          b ((Fin.cons v (fun i : Fin m ↦
            if hi : i.val < m - (q + 1) then prefixVals' ⟨i.val, hi⟩
            else
              let t : ℕ := i.val - (m - (q + 1))
              have ht : t < q + 1 := by
                have hi_lt : i.val < m := i.isLt
                have hge : m - (q + 1) ≤ i.val := Nat.le_of_not_lt hi
                dsimp only [t]; omega
              (Fin.cons (α := fun _ ↦ ℕ) k₀ y) ⟨t, ht⟩)) ∘ π)) := by
      ext y
      congr 2
      ext j
      cases j using Fin.cases with
      | zero => simp
      | succ i =>
        simp only [Fin.cons_succ]
        by_cases hi' : i.val < m - (q + 1)
        · have hi : i.val < m - q := by omega
          rw [dite_eq_left hi, dite_eq_left hi']
        · by_cases hieq : i.val = m - (q + 1)
          · have hi : i.val < m - q := by omega
            rw [dite_eq_left hi, dite_eq_right hi']
            have hsub : i.val - (m - (q + 1)) = 0 := by omega
            have hfin : (⟨i.val - (m - (q + 1)), by omega⟩ : Fin (q + 1)) = 0 := Fin.ext hsub
            rw [hfin, Fin.cons_zero]
            exact congrArg prefixVals (Fin.ext (by simp [hieq]))
          · have hi : ¬ i.val < m - q := by omega
            rw [dite_eq_right hi, dite_eq_right hi']
            have hltq : i.val - (m - q) < q := by omega
            have hsucc : (⟨i.val - (m - (q + 1)), by
                  have hi_lt : i.val < m := i.isLt; omega⟩ : Fin (q + 1)) =
                (⟨i.val - (m - q), hltq⟩ : Fin q).succ := by
              ext; simp; omega
            rw [hsucc, Fin.cons_succ]
    simpa only [heq] using hc k₀

private theorem exists_iteratedSum_combine_zero {m : ℕ}
    (b : (Fin (m + 1) → ℕ) → ℝ)
    (k₀ : Fin (m + 1)) (v₀ : ℕ)
    (hclosed : ∀ π : Equiv.Perm (Fin (m + 1)), π k₀ = 0 →
      ∃ C : ℝ, HasIteratedSeriesSum (fun tail : Fin m → ℕ ↦
        b ((Fin.cons v₀ tail) ∘ π)) (C : EReal))
    (p : ℕ) (S : Finset (Fin (m + 1))) (vals : Fin (m + 1) → ℕ)
    (hk₀ : k₀ ∈ S) (hvk₀ : vals k₀ = v₀) (hp : S.card + p = m + 1)
    (order : Fin p ↪ Fin (m + 1)) (hdisj : ∀ r : Fin p, order r ∉ S) :
    ∃ C : ℝ, HasIteratedSeriesSum (fun y : Fin p → ℕ ↦
      b (combineFixedFree S vals order y)) (C : EReal) := by
  obtain ⟨π, hπk₀, hπS, hπorder⟩ := exists_perm_split S k₀ hk₀ hp order hdisj
  have hS_pos : 0 < S.card := Finset.card_pos.mpr ⟨k₀, hk₀⟩
  have hq : p ≤ m := by omega
  have hclosed_π := hclosed π hπk₀
  let prefixVals : Fin (m - p) → ℕ := fun i ↦ vals (π.symm ⟨1 + i.val, by omega⟩)
  obtain ⟨C, hC⟩ :=
    exists_iteratedSum_of_tail_perm_aux b π v₀ hclosed_π (m - p) p hq rfl prefixVals
  refine ⟨C, ?_⟩
  have heq : (fun y : Fin p → ℕ ↦ b (combineFixedFree S vals order y)) =
      (fun y : Fin p → ℕ ↦ b ((Fin.cons v₀ (fun i : Fin m ↦
        if hi : i.val < m - p then prefixVals ⟨i.val, hi⟩
        else y ⟨i.val - (m - p), by omega⟩)) ∘ π)) := by
    ext y
    congr 1
    ext j
    rw [Function.comp_apply]
    by_cases hj0 : (π j).val = 0
    · have hj_eq : π j = 0 := Fin.ext hj0
      have hjk₀ : j = k₀ := π.injective (hj_eq.trans hπk₀.symm)
      subst hjk₀
      rw [hπk₀, Fin.cons_zero, combineFixedFree_mem vals order y hk₀, hvk₀]
    · have hpos : ∃ t : Fin m, t.succ = π j :=
        ⟨⟨(π j).val - 1, by have := (π j).isLt; omega⟩, Fin.ext (by simp; omega)⟩
      obtain ⟨t, ht⟩ := hpos
      rw [← ht, Fin.cons_succ]
      have ht_eq : t.val + 1 = (π j).val := by
        have := congrArg Fin.val ht
        simpa using this
      by_cases hjS : j ∈ S
      · have hπjS : (π j).val < S.card := hπS j hjS
        have hti : t.val < m - p := by omega
        rw [dite_eq_left hti, combineFixedFree_mem vals order y hjS]
        have hsymm : π.symm ⟨1 + t.val, by omega⟩ = j := by
          apply π.injective
          rw [Equiv.apply_symm_apply]
          ext; simp; omega
        exact congrArg vals hsymm.symm
      · have himg : Finset.univ.image (fun r : Fin p ↦ order r) = Finset.univ.filter (· ∉ S) := by
          apply Finset.eq_of_subset_of_card_le
          · intro x hx
            obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdisj r⟩
          · rw [Finset.card_image_of_injective _ order.injective, Finset.card_univ,
              Fintype.card_fin]
            have hsum := Finset.card_filter_add_card_filter_not
              (s := (Finset.univ : Finset (Fin (m + 1)))) (p := (· ∈ S))
            simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_univ,
              Fintype.card_fin] at hsum
            omega
        have hjP : j ∈ Finset.univ.filter (· ∉ S) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjS⟩
        rw [← himg] at hjP
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hjP
        have hord := hπorder r
        have hti : ¬ t.val < m - p := by
          have htval : t.val + 1 = S.card + r.val := by
            have := congrArg Fin.val (ht.trans hord)
            simpa using this
          omega
        rw [dite_eq_right hti, combineFixedFree_order vals order hdisj y r]
        congr 1; ext
        have htval : t.val + 1 = S.card + r.val := by
          have := congrArg Fin.val (ht.trans hord)
          simpa using this
        simp; omega
  simpa only [heq] using hC

private theorem hasSeqSum_finset_sum {L : ℕ} (c : ℕ → ℕ → ℝ) (C : ℕ → ℝ)
    (h : ∀ k < L, HasSeqSum (c k) (C k)) :
    HasSeqSum (fun j ↦ ∑ k ∈ Finset.range L, c k j) (∑ k ∈ Finset.range L, C k) := by
  induction L with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    rw [hasSeqSum_iff]
    have hfn : seqPartialSum (fun _ : ℕ ↦ (0 : ℝ)) = fun _ ↦ (0 : ℝ) := by
      ext k; simp [seqPartialSum_def]
    rw [hfn]; exact tendsto_const_nhds
  | succ L ih =>
    have hprev := ih (fun k hk ↦ h k (Nat.lt_succ_of_lt hk))
    have hlast := h L (Nat.lt_succ_self L)
    simpa only [Finset.sum_range_succ] using hprev.add hlast

private theorem hasIteratedSeriesSum_insertNth_shift :
    ∀ {p : ℕ} (u : (Fin (p + 1) → ℕ) → ℝ) (r₀ : Fin (p + 1)) (L₀ : ℕ)
      (S_full : ℝ) (C_slice : ℕ → ℝ),
      HasIteratedSeriesSum u (S_full : EReal) →
      (∀ k < L₀,
        HasIteratedSeriesSum (fun tail : Fin p → ℕ ↦ u (Fin.insertNth r₀ k tail))
          (C_slice k : EReal)) →
      HasIteratedSeriesSum
        (fun y : Fin (p + 1) → ℕ ↦ u (Function.update y r₀ (y r₀ + L₀)))
        ((S_full - ∑ k ∈ Finset.range L₀, C_slice k : ℝ) : EReal)
  | 0, u, r₀, L₀, S_full, C_slice, hfull, hslice => by
    have hr0 : r₀ = (0 : Fin 1) := Fin.eq_zero r₀
    subst hr0
    rw [hasIteratedSeriesSum_succ_iff] at hfull
    obtain ⟨c, hc, hsc⟩ := hfull
    rw [hasExtendedSeqSum_coe_iff] at hsc
    have hc_eq : ∀ k < L₀, c k = C_slice k := fun k hk ↦ by
      have h1 : HasIteratedSeriesSum (fun _ : Fin 0 → ℕ ↦ u (Fin.cons k Fin.elim0))
          (c k : EReal) := by
        have hf : (fun _ : Fin 0 → ℕ ↦ u (Fin.cons k Fin.elim0)) =
            (fun t : Fin 0 → ℕ ↦ u (Fin.cons k t)) := by
          ext t; congr 1
          have ht : t = Fin.elim0 := funext fun i ↦ i.elim0
          rw [ht]
        rw [hf]; exact hc k
      have h2 : HasIteratedSeriesSum (fun _ : Fin 0 → ℕ ↦ u (Fin.cons k Fin.elim0))
          (C_slice k : EReal) := by
        have hf : (fun _ : Fin 0 → ℕ ↦ u (Fin.cons k Fin.elim0)) =
            (fun t : Fin 0 → ℕ ↦ u (Fin.insertNth 0 k t)) := by
          ext t; congr 1
          have ht : t = Fin.elim0 := funext fun i ↦ i.elim0
          rw [ht, Fin.insertNth_zero']
        rw [hf]; exact hslice k hk
      exact EReal.coe_eq_coe_iff.mp (h1.unique h2)
    have hsum_eq : ∑ k ∈ Finset.range L₀, c k = ∑ k ∈ Finset.range L₀, C_slice k :=
      Finset.sum_congr rfl fun k hk ↦ hc_eq k (Finset.mem_range.mp hk)
    have hsh := hasIteratedSeriesSum_shift_head (L := L₀) (S := S_full)
      (T := S_full - ∑ k ∈ Finset.range L₀, C_slice k) hc ⟨c, hc, hasExtendedSeqSum_coe_iff.mpr hsc⟩
      (by rw [hsum_eq]; ring)
    have heq : (fun y : Fin 1 → ℕ ↦ u (Function.update y 0 (y 0 + L₀))) =
        (fun x : Fin 1 → ℕ ↦ u (Fin.cons (x 0 + L₀) (Fin.tail x))) := by
      ext y; congr 1; ext i; have : i = 0 := Fin.eq_zero i; subst this; simp
    simpa only [heq] using hsh
  | p + 1, u, r₀, L₀, S_full, C_slice, hfull, hslice => by
    cases r₀ using Fin.cases with
    | zero =>
      rw [hasIteratedSeriesSum_succ_iff] at hfull
      obtain ⟨c, hc, hsc⟩ := hfull
      rw [hasExtendedSeqSum_coe_iff] at hsc
      have hc_eq : ∀ k < L₀, c k = C_slice k := fun k hk ↦ by
        have h2 : HasIteratedSeriesSum (fun tail : Fin (p + 1) → ℕ ↦ u (Fin.cons k tail))
            (C_slice k : EReal) := by
          simpa only [Fin.insertNth_zero'] using hslice k hk
        exact EReal.coe_eq_coe_iff.mp ((hc k).unique h2)
      have hsum_eq : ∑ k ∈ Finset.range L₀, c k = ∑ k ∈ Finset.range L₀, C_slice k :=
        Finset.sum_congr rfl fun k hk ↦ hc_eq k (Finset.mem_range.mp hk)
      have hsh := hasIteratedSeriesSum_shift_head (L := L₀) (S := S_full)
        (T := S_full - ∑ k ∈ Finset.range L₀, C_slice k) hc
        ⟨c, hc, hasExtendedSeqSum_coe_iff.mpr hsc⟩ (by rw [hsum_eq]; ring)
      have heq : (fun y : Fin (p + 2) → ℕ ↦ u (Function.update y 0 (y 0 + L₀))) =
          (fun x : Fin (p + 2) → ℕ ↦ u (Fin.cons (x 0 + L₀) (Fin.tail x))) := by
        ext y; congr 1; ext i; cases i using Fin.cases <;> simp [Fin.tail]
      simpa only [heq] using hsh
    | succ q =>
      rw [hasIteratedSeriesSum_succ_iff] at hfull
      obtain ⟨c, hc, hsc⟩ := hfull
      rw [hasExtendedSeqSum_coe_iff] at hsc
      have hslice_prod : ∀ k < L₀, ∃ dk : ℕ → ℝ,
          (∀ j₀ : ℕ, HasIteratedSeriesSum (fun tail' : Fin p → ℕ ↦
            u (Fin.cons j₀ (Fin.insertNth q k tail'))) (dk j₀ : EReal)) ∧
          HasSeqSum dk (C_slice k) := by
        intro k hk
        have hsk := hslice k hk
        rw [hasIteratedSeriesSum_succ_iff] at hsk
        obtain ⟨dk, hdk, hsdk⟩ := hsk
        rw [hasExtendedSeqSum_coe_iff] at hsdk
        refine ⟨dk, fun j₀ ↦ ?_, hsdk⟩
        have hdk0 := hdk j₀
        have heq_s : (fun tail' : Fin p → ℕ ↦ u (Fin.insertNth q.succ k (Fin.cons j₀ tail'))) =
            (fun tail' : Fin p → ℕ ↦ u (Fin.cons j₀ (Fin.insertNth q k tail'))) := by
          ext tail'; congr 1; exact Fin.insertNth_succ_cons q k j₀ tail'
        simpa only [heq_s] using hdk0
      let c_slice : ℕ → ℕ → ℝ := fun k ↦
        if hk : k < L₀ then Classical.choose (hslice_prod k hk) else fun _ ↦ 0
      have hc_slice : ∀ k < L₀, ∀ j₀ : ℕ,
          HasIteratedSeriesSum (fun tail' : Fin p → ℕ ↦
            u (Fin.cons j₀ (Fin.insertNth q k tail'))) (c_slice k j₀ : EReal) := by
        intro k hk j₀
        simp only [c_slice, dite_eq_left hk]
        exact (Classical.choose_spec (hslice_prod k hk)).1 j₀
      have hsum_slice : ∀ k < L₀, HasSeqSum (c_slice k) (C_slice k) := by
        intro k hk
        simp only [c_slice, dite_eq_left hk]
        exact (Classical.choose_spec (hslice_prod k hk)).2
      let d : ℕ → ℝ := fun j₀ ↦ c j₀ - ∑ k ∈ Finset.range L₀, c_slice k j₀
      have hd : ∀ j₀ : ℕ, HasIteratedSeriesSum (fun tail : Fin (p + 1) → ℕ ↦
          u (Fin.cons j₀ (Function.update tail q (tail q + L₀)))) (d j₀ : EReal) := by
        intro j₀
        exact hasIteratedSeriesSum_insertNth_shift
          (fun tail : Fin (p + 1) → ℕ ↦ u (Fin.cons j₀ tail)) q L₀ (c j₀)
          (fun k ↦ c_slice k j₀) (hc j₀) (fun k hk ↦ hc_slice k hk j₀)
      have hsd : HasSeqSum d (S_full - ∑ k ∈ Finset.range L₀, C_slice k) :=
        hsc.sub (hasSeqSum_finset_sum c_slice C_slice hsum_slice)
      rw [hasIteratedSeriesSum_succ_iff]
      refine ⟨d, fun j₀ ↦ ?_, hasExtendedSeqSum_coe_iff.mpr hsd⟩
      have heq_u : (fun tail : Fin (p + 1) → ℕ ↦
          u (Function.update (Fin.cons j₀ tail) q.succ
            (Fin.cons (α := fun _ ↦ ℕ) j₀ tail q.succ + L₀))) =
          (fun tail : Fin (p + 1) → ℕ ↦
            u (Fin.cons j₀ (Function.update tail q (tail q + L₀)))) := by
        ext tail; congr 1; ext i; cases i using Fin.cases with
        | zero => exact Function.update_of_ne (Fin.succ_ne_zero q).symm _ _
        | succ r =>
          by_cases hr : r = q
          · subst hr; simp
          · simp [hr, Fin.succ_inj]
      simpa only [heq_u] using hd j₀

/-- If every coordinate-permuted slice of `b : (Fin (m + 1) → ℕ) → ℝ` fixing coordinate `k₀` to
`v₀` has a finite `m`-fold iterated sum, then fixing any superset `S ∋ k₀` (with `vals k₀ = v₀`)
and summing the remaining `p` coordinates in any injective `order` with lower shifts `L` (at most
`w` nonzero shifts) also has a finite `p`-fold iterated sum. -/
theorem exists_iteratedSum_combine_shifted_weight {m : ℕ}
    (b : (Fin (m + 1) → ℕ) → ℝ)
    (k₀ : Fin (m + 1)) (v₀ : ℕ)
    (hclosed : ∀ π : Equiv.Perm (Fin (m + 1)), π k₀ = 0 →
      ∃ C : ℝ, HasIteratedSeriesSum (fun tail : Fin m → ℕ ↦
        b ((Fin.cons v₀ tail) ∘ π)) (C : EReal))
    (w p : ℕ) (S : Finset (Fin (m + 1))) (vals : Fin (m + 1) → ℕ)
    (hk₀ : k₀ ∈ S) (hvk₀ : vals k₀ = v₀) (hp : S.card + p = m + 1)
    (order : Fin p ↪ Fin (m + 1)) (hdisj : ∀ r : Fin p, order r ∉ S) (L : Fin p → ℕ)
    (hw : (Finset.univ.filter fun r : Fin p ↦ L r ≠ 0).card ≤ w) :
    ∃ C : ℝ, HasIteratedSeriesSum (fun y : Fin p → ℕ ↦
      b (combineFixedFree S vals order fun r ↦ y r + L r)) (C : EReal) := by
  induction w generalizing p S vals order L with
  | zero =>
    have hL0 : ∀ r : Fin p, L r = 0 := fun r ↦ by
      by_contra hne
      have hpos : 0 < (Finset.univ.filter fun q : Fin p ↦ L q ≠ 0).card :=
        Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hne⟩⟩
      omega
    obtain ⟨C, hC⟩ :=
      exists_iteratedSum_combine_zero b k₀ v₀ hclosed p S vals hk₀ hvk₀ hp order hdisj
    refine ⟨C, ?_⟩
    have heq : (fun y : Fin p → ℕ ↦ b (combineFixedFree S vals order fun r ↦ y r + L r)) =
        (fun y : Fin p → ℕ ↦ b (combineFixedFree S vals order y)) := by
      ext y; congr 2; ext r; simp [hL0 r]
    simpa only [heq] using hC
  | succ w ih =>
    by_cases hall0 : ∀ r : Fin p, L r = 0
    · have hw0 : (Finset.univ.filter fun r : Fin p ↦ L r ≠ 0).card ≤ 0 := by
        have : (Finset.univ.filter fun r : Fin p ↦ L r ≠ 0) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun r _ ↦ not_not.mpr (hall0 r)
        rw [this, Finset.card_empty]
      exact ih p S vals hk₀ hvk₀ hp order hdisj L (Nat.le_trans hw0 (Nat.zero_le w))
    · push Not at hall0
      obtain ⟨r₀, hr₀⟩ := hall0
      cases p with
      | zero => exact r₀.elim0
      | succ p' =>
        let L0 : Fin (p' + 1) → ℕ := Function.update L r₀ 0
        have hw0 : (Finset.univ.filter fun r : Fin (p' + 1) ↦ L0 r ≠ 0).card ≤ w := by
          have hsub : (Finset.univ.filter fun r : Fin (p' + 1) ↦ L0 r ≠ 0) ⊆
              (Finset.univ.filter fun r : Fin (p' + 1) ↦ L r ≠ 0).erase r₀ := by
            intro r hr
            rw [Finset.mem_filter] at hr
            refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
            · rintro rfl; simp [L0] at hr
            · intro hLr
              have hne : r ≠ r₀ := fun heq ↦ hr.2 (by simp [L0, heq])
              exact hr.2 (by simp [L0, hne, hLr])
          have hcard := Finset.card_le_card hsub
          have hmem : r₀ ∈ Finset.univ.filter fun r : Fin (p' + 1) ↦ L r ≠ 0 :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, hr₀⟩
          rw [Finset.card_erase_of_mem hmem] at hcard
          omega
        obtain ⟨S_full, hfull⟩ := ih (p' + 1) S vals hk₀ hvk₀ hp order hdisj L0 hw0
        let u : (Fin (p' + 1) → ℕ) → ℝ := fun y ↦
          b (combineFixedFree S vals order fun r ↦ y r + L0 r)
        have hslice_ex : ∀ k : ℕ, ∃ C : ℝ,
            HasIteratedSeriesSum (fun tail : Fin p' → ℕ ↦ u (Fin.insertNth r₀ k tail))
              (C : EReal) := by
          intro k
          let S' := insert (order r₀) S
          have hk₀' : k₀ ∈ S' := Finset.mem_insert_of_mem hk₀
          have hvk₀' : Function.update vals (order r₀) k k₀ = v₀ := by
            have hne : k₀ ≠ order r₀ := fun heq ↦ hdisj r₀ (heq ▸ hk₀)
            rw [Function.update_of_ne hne, hvk₀]
          have hS'_card : S'.card = S.card + 1 := Finset.card_insert_of_notMem (hdisj r₀)
          have hp' : S'.card + p' = m + 1 := by omega
          let order' : Fin p' ↪ Fin (m + 1) :=
            ⟨fun r : Fin p' ↦ order (r₀.succAbove r),
              fun _ _ heq ↦ Fin.succAbove_right_injective (order.injective heq)⟩
          have hdisj' : ∀ q : Fin p', order' q ∉ S' := fun q hq ↦ by
            rcases Finset.mem_insert.mp hq with heq | hqS
            · exact Fin.succAbove_ne r₀ q (order.injective heq)
            · exact hdisj (r₀.succAbove q) hqS
          let L' : Fin p' → ℕ := fun q ↦ L0 (r₀.succAbove q)
          have hw' : (Finset.univ.filter fun q : Fin p' ↦ L' q ≠ 0).card ≤ w := by
            let emb : Fin p' ↪ Fin (p' + 1) :=
              ⟨r₀.succAbove, fun _ _ heq ↦ Fin.succAbove_right_injective heq⟩
            have himg : (Finset.univ.filter fun q : Fin p' ↦ L' q ≠ 0).map emb ⊆
                Finset.univ.filter fun r : Fin (p' + 1) ↦ L0 r ≠ 0 := by
              intro r hr
              obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hr
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩
            rw [← Finset.card_map emb]
            exact le_trans (Finset.card_le_card himg) hw0
          obtain ⟨C_k, hC_k⟩ :=
            ih p' S' (Function.update vals (order r₀) k) hk₀' hvk₀' hp' order' hdisj' L' hw'
          refine ⟨C_k, ?_⟩
          have heq_slice : (fun tail : Fin p' → ℕ ↦ u (Fin.insertNth r₀ k tail)) =
              (fun tail : Fin p' → ℕ ↦
                b (combineFixedFree S' (Function.update vals (order r₀) k) order'
                  fun q ↦ tail q + L' q)) := by
            ext tail
            dsimp only [u]
            have harg : (fun r : Fin (p' + 1) ↦
                Fin.insertNth (α := fun _ ↦ ℕ) r₀ k tail r + L0 r) =
                Fin.insertNth r₀ k (fun q : Fin p' ↦ tail q + L' q) := by
              ext r
              rcases Fin.eq_self_or_eq_succAbove r₀ r with rfl | ⟨q, rfl⟩
              · simp [L0]
              · simp [L']
            rw [harg]
            exact congrArg b (combineFixedFree_insert vals hdisj r₀ k _)
          simpa only [heq_slice] using hC_k
        let C_slice : ℕ → ℝ := fun k ↦ Classical.choose (hslice_ex k)
        have hslice : ∀ k < L r₀,
            HasIteratedSeriesSum (fun tail : Fin p' → ℕ ↦ u (Fin.insertNth r₀ k tail))
              (C_slice k : EReal) := fun k _ ↦ Classical.choose_spec (hslice_ex k)
        refine ⟨S_full - ∑ k ∈ Finset.range (L r₀), C_slice k, ?_⟩
        have hsh := hasIteratedSeriesSum_insertNth_shift u r₀ (L r₀) S_full C_slice hfull hslice
        have heq_L : (fun y : Fin (p' + 1) → ℕ ↦
            b (combineFixedFree S vals order fun r ↦ y r + L r)) =
            (fun y : Fin (p' + 1) → ℕ ↦ u (Function.update y r₀ (y r₀ + L r₀))) := by
          ext y
          dsimp only [u]
          congr 2
          ext r
          by_cases hr : r = r₀
          · subst hr; simp [L0]
          · simp [L0, hr]
        simpa only [heq_L] using hsh

/-- Convergence of the slab-shifted `m`-fold iterated series of `(Fin.cons d …) ∘ σ` when `σ μ ≠ 0`
and all outermost-fixed coordinate permutations of `b` have finite iterated sums. -/
theorem exists_iteratedSum_combine_shifted {m : ℕ}
    (b : (Fin (m + 1) → ℕ) → ℝ)
    (hclosed : ∀ (π : Equiv.Perm (Fin (m + 1))) (v : ℕ) (k₀ : Fin (m + 1)), π k₀ = 0 →
      ∃ C : ℝ, HasIteratedSeriesSum (fun tail : Fin m → ℕ ↦
        b ((Fin.cons v tail) ∘ π)) (C : EReal))
    (d : ℕ) (μ : Fin (m + 1)) (σ : Equiv.Perm (Fin (m + 1))) (hσ : σ μ ≠ 0) :
    ∃ C : ℝ, HasIteratedSeriesSum (fun y : Fin m → ℕ ↦
      b ((Fin.cons d fun r : Fin m ↦
        y r + (if (σ.symm r.succ) < μ then d + 1 else d)) ∘ σ)) (C : EReal) := by
  let k₀ : Fin (m + 1) := σ.symm 0
  have hk₀_ne : k₀ ≠ μ := by
    intro heq
    have : σ k₀ = σ μ := congrArg σ heq
    simp [k₀] at this
    exact hσ this.symm
  let S : Finset (Fin (m + 1)) := {k₀}
  have hk₀_mem : k₀ ∈ S := Finset.mem_singleton_self k₀
  have hcard : S.card + m = m + 1 := by simp [S]; ring
  let order : Fin m ↪ Fin (m + 1) :=
    ⟨fun r : Fin m ↦ σ.symm r.succ, fun _ _ heq ↦ Fin.succ_injective _ (σ.symm.injective heq)⟩
  have hdisj : ∀ r : Fin m, order r ∉ S := fun r hr ↦ by
    rw [Finset.mem_singleton] at hr
    exact Fin.succ_ne_zero r (σ.symm.injective hr)
  let vals : Fin (m + 1) → ℕ := fun _ ↦ d
  let L : Fin m → ℕ := fun r ↦ if (σ.symm r.succ) < μ then d + 1 else d
  have hcard_L : (Finset.univ.filter fun r : Fin m ↦ L r ≠ 0).card ≤ m :=
    (Finset.card_filter_le _ _).trans (by simp)
  obtain ⟨C, hC⟩ :=
    exists_iteratedSum_combine_shifted_weight b k₀ d (fun π hπ ↦ hclosed π d k₀ hπ)
      m m S vals hk₀_mem rfl hcard order hdisj L hcard_L
  refine ⟨C, ?_⟩
  have heq : (fun y : Fin m → ℕ ↦
      b ((Fin.cons d fun r : Fin m ↦
        y r + (if (σ.symm r.succ) < μ then d + 1 else d)) ∘ σ)) =
      (fun y : Fin m → ℕ ↦ b (combineFixedFree S vals order fun r ↦ y r + L r)) := by
    ext y
    congr 1
    ext i
    rw [Function.comp_apply]
    rcases Fin.eq_zero_or_eq_succ (σ i) with h0 | ⟨r, hr⟩
    · have hi : i = k₀ := by
        apply σ.injective; rw [h0]; simp [k₀]
      subst hi
      rw [h0, Fin.cons_zero, combineFixedFree_mem vals order _ hk₀_mem]
    · have hri : order r = i := by
        change σ.symm r.succ = i
        rw [← hr, Equiv.symm_apply_apply]
      rw [hr, Fin.cons_succ, ← hri, combineFixedFree_order vals order hdisj]
  simpa only [heq] using hC

/-- Decomposing an `(m + 1)`-fold iterated series along coordinate `r₀` into the finite sum of its
first `L₀` `m`-dimensional slices plus the `L₀`-shifted `(m + 1)`-fold tail series. -/
theorem hasIteratedSeriesSum_eq_sum_lt_add_shift :
    ∀ {m : ℕ} (u : (Fin (m + 1) → ℕ) → ℝ) (r₀ : Fin (m + 1)) (L₀ : ℕ)
      (T : ℝ) (C_slice : ℕ → ℝ),
      HasIteratedSeriesSum
        (fun y : Fin (m + 1) → ℕ ↦ u (Function.update y r₀ (y r₀ + L₀))) (T : EReal) →
      (∀ k < L₀,
        HasIteratedSeriesSum (fun tail : Fin m → ℕ ↦ u (Fin.insertNth r₀ k tail))
          (C_slice k : EReal)) →
      HasIteratedSeriesSum u ((T + ∑ k ∈ Finset.range L₀, C_slice k : ℝ) : EReal)
  | 0, u, r₀, L₀, T, C_slice, hT, hC => by
    have hr0 : r₀ = (0 : Fin 1) := Fin.eq_zero r₀
    subst hr0
    rw [hasIteratedSeriesSum_succ_iff] at hT
    obtain ⟨d, hd, hsd⟩ := hT
    rw [hasExtendedSeqSum_coe_iff] at hsd
    have hsh : HasIteratedSeriesSum
        (fun x : Fin 1 → ℕ ↦ u (Fin.cons (x 0 + L₀) (Fin.tail x))) (T : EReal) := by
      have heq : (fun x : Fin 1 → ℕ ↦ u (Fin.cons (x 0 + L₀) (Fin.tail x))) =
          (fun y : Fin 1 → ℕ ↦ u (Function.update y 0 (y 0 + L₀))) := by
        ext y; congr 1; ext i; have : i = 0 := Fin.eq_zero i; subst this; simp
      rw [heq]; exact (hasIteratedSeriesSum_succ_iff).mpr ⟨d, hd, hasExtendedSeqSum_coe_iff.mpr hsd⟩
    exact hasIteratedSeriesSum_of_shift_head
      (fun k hk ↦ by simpa only [Fin.insertNth_zero'] using hC k hk) hsh rfl
  | p + 1, u, r₀, L₀, T, C_slice, hT, hC => by
    cases r₀ using Fin.cases with
    | zero =>
      rw [hasIteratedSeriesSum_succ_iff] at hT
      obtain ⟨d, hd, hsd⟩ := hT
      rw [hasExtendedSeqSum_coe_iff] at hsd
      have hsh : HasIteratedSeriesSum
          (fun x : Fin (p + 2) → ℕ ↦ u (Fin.cons (x 0 + L₀) (Fin.tail x))) (T : EReal) := by
        have heq : (fun x : Fin (p + 2) → ℕ ↦ u (Fin.cons (x 0 + L₀) (Fin.tail x))) =
            (fun y : Fin (p + 2) → ℕ ↦ u (Function.update y 0 (y 0 + L₀))) := by
          ext y; congr 1; ext i; cases i using Fin.cases <;> simp [Fin.tail]
        rw [heq]
        exact (hasIteratedSeriesSum_succ_iff).mpr ⟨d, hd, hasExtendedSeqSum_coe_iff.mpr hsd⟩
      exact hasIteratedSeriesSum_of_shift_head
        (fun k hk ↦ by simpa only [Fin.insertNth_zero'] using hC k hk) hsh rfl
    | succ q =>
      rw [hasIteratedSeriesSum_succ_iff] at hT
      obtain ⟨d, hd, hsd⟩ := hT
      rw [hasExtendedSeqSum_coe_iff] at hsd
      have hslice_prod : ∀ k < L₀, ∃ dk : ℕ → ℝ,
          (∀ j₀ : ℕ, HasIteratedSeriesSum (fun tail' : Fin p → ℕ ↦
            u (Fin.cons j₀ (Fin.insertNth q k tail'))) (dk j₀ : EReal)) ∧
          HasSeqSum dk (C_slice k) := by
        intro k hk
        have hsk := hC k hk
        rw [hasIteratedSeriesSum_succ_iff] at hsk
        obtain ⟨dk, hdk, hsdk⟩ := hsk
        rw [hasExtendedSeqSum_coe_iff] at hsdk
        refine ⟨dk, fun j₀ ↦ ?_, hsdk⟩
        have hdk0 := hdk j₀
        have heq_s : (fun tail' : Fin p → ℕ ↦ u (Fin.insertNth q.succ k (Fin.cons j₀ tail'))) =
            (fun tail' : Fin p → ℕ ↦ u (Fin.cons j₀ (Fin.insertNth q k tail'))) := by
          ext tail'; congr 1; exact Fin.insertNth_succ_cons q k j₀ tail'
        simpa only [heq_s] using hdk0
      let c_slice : ℕ → ℕ → ℝ := fun k ↦
        if hk : k < L₀ then Classical.choose (hslice_prod k hk) else fun _ ↦ 0
      have hc_slice : ∀ k < L₀, ∀ j₀ : ℕ,
          HasIteratedSeriesSum (fun tail' : Fin p → ℕ ↦
            u (Fin.cons j₀ (Fin.insertNth q k tail'))) (c_slice k j₀ : EReal) := by
        intro k hk j₀
        simp only [c_slice, dite_eq_left hk]
        exact (Classical.choose_spec (hslice_prod k hk)).1 j₀
      have hsum_slice : ∀ k < L₀, HasSeqSum (c_slice k) (C_slice k) := by
        intro k hk
        simp only [c_slice, dite_eq_left hk]
        exact (Classical.choose_spec (hslice_prod k hk)).2
      let full_j0 : ℕ → ℝ := fun j₀ ↦ d j₀ + ∑ k ∈ Finset.range L₀, c_slice k j₀
      have hfull_j0 : ∀ j₀ : ℕ, HasIteratedSeriesSum (fun tail : Fin (p + 1) → ℕ ↦
          u (Fin.cons j₀ tail)) (full_j0 j₀ : EReal) := by
        intro j₀
        have hdj0 : HasIteratedSeriesSum (fun tail : Fin (p + 1) → ℕ ↦
            u (Fin.cons j₀ (Function.update tail q (tail q + L₀)))) (d j₀ : EReal) := by
          have heq_u : (fun tail : Fin (p + 1) → ℕ ↦
              u (Fin.cons j₀ (Function.update tail q (tail q + L₀)))) =
              (fun tail : Fin (p + 1) → ℕ ↦
                u (Function.update (Fin.cons j₀ tail) q.succ
                  (Fin.cons (α := fun _ ↦ ℕ) j₀ tail q.succ + L₀))) := by
            ext tail; congr 1; ext i; cases i using Fin.cases with
            | zero => exact (Function.update_of_ne (Fin.succ_ne_zero q).symm _ _).symm
            | succ r =>
              by_cases hr : r = q
              · subst hr; simp
              · simp [hr, Fin.succ_inj]
          rw [heq_u]; exact hd j₀
        exact hasIteratedSeriesSum_eq_sum_lt_add_shift
          (fun tail : Fin (p + 1) → ℕ ↦ u (Fin.cons j₀ tail)) q L₀ (d j₀)
          (fun k ↦ c_slice k j₀) hdj0 (fun k hk ↦ hc_slice k hk j₀)
      have hsum_full : HasSeqSum full_j0 (T + ∑ k ∈ Finset.range L₀, C_slice k) :=
        hsd.add (hasSeqSum_finset_sum c_slice C_slice hsum_slice)
      exact (hasIteratedSeriesSum_succ_iff).mpr
        ⟨full_j0, hfull_j0, hasExtendedSeqSum_coe_iff.mpr hsum_full⟩

/-- Telescopic convergence criterion: if `u : (Fin (m + 1) → ℕ) → ℝ` vanishes whenever
`L r ≤ tail r` for all `r`, and for every `l` and `k < L l` the `m`-dimensional slice fixing
coordinate `l` to `k` and shifting coordinates `< l` by `L` has a finite iterated sum, then `u`
has a finite `(m + 1)`-fold iterated sum. -/
theorem hasIteratedSeriesSum_of_shifted_slices {m : ℕ}
    (u : (Fin (m + 1) → ℕ) → ℝ) (L : Fin (m + 1) → ℕ)
    (hvanish : ∀ tail : Fin (m + 1) → ℕ, (∀ r : Fin (m + 1), L r ≤ tail r) → u tail = 0)
    (hslices : ∀ (l : Fin (m + 1)) (k : ℕ), k < L l → ∃ C : ℝ,
      HasIteratedSeriesSum (fun y : Fin m → ℕ ↦
        u (l.insertNth (α := fun _ ↦ ℕ) k fun q ↦
          y q + if q.val < l.val then L ⟨q.val, by omega⟩ else 0)) (C : EReal)) :
    ∃ S : ℝ, HasIteratedSeriesSum u (S : EReal) := by
  classical
  have hstep : ∀ k (p : ℕ), p ≤ m + 1 → p = k → ∃ S : ℝ,
      HasIteratedSeriesSum (fun z : Fin (m + 1) → ℕ ↦
        u (fun i : Fin (m + 1) ↦ z i + if i.val < (m + 1) - p then L i else 0)) (S : EReal) := by
    intro k
    induction k with
    | zero =>
      intro p hp hpk
      subst hpk
      refine ⟨0, ?_⟩
      have heq : (fun z : Fin (m + 1) → ℕ ↦
          u (fun i : Fin (m + 1) ↦ z i + if i.val < (m + 1) - 0 then L i else 0)) =
          fun _ ↦ (0 : ℝ) := by
        ext z
        apply hvanish
        intro r
        have hlt : r.val < (m + 1) - 0 := by omega
        rw [ite_eq_left hlt]
        omega
      simpa only [heq, EReal.coe_zero] using (hasIteratedSeriesSum_zero_const (n := m + 1))
    | succ k ih =>
      intro p hp hpk
      have hp' : k ≤ m + 1 := by omega
      obtain ⟨T, hT⟩ := ih k hp' rfl
      let r₀ : Fin (m + 1) := ⟨m - k, by omega⟩
      have hr₀_eq : (m + 1) - p = r₀.val := by dsimp only [r₀]; omega
      let g : (Fin (m + 1) → ℕ) → ℝ := fun z ↦
        u (fun i : Fin (m + 1) ↦ z i + if i.val < (m + 1) - p then L i else 0)
      have hT' : HasIteratedSeriesSum
          (fun y : Fin (m + 1) → ℕ ↦ g (Function.update y r₀ (y r₀ + L r₀))) (T : EReal) := by
        have heq : (fun y : Fin (m + 1) → ℕ ↦ g (Function.update y r₀ (y r₀ + L r₀))) =
            (fun z : Fin (m + 1) → ℕ ↦
              u (fun i : Fin (m + 1) ↦ z i + if i.val < (m + 1) - k then L i else 0)) := by
          ext z
          dsimp only [g]
          congr 1
          ext i
          by_cases hi : i = r₀
          · subst hi
            have hnot : ¬ r₀.val < (m + 1) - p := by omega
            have hlt : r₀.val < (m + 1) - k := by omega
            rw [Function.update_self, ite_eq_right hnot, ite_eq_left hlt, Nat.add_zero]
          · rw [Function.update_of_ne hi]
            have hiff : i.val < (m + 1) - p ↔ i.val < (m + 1) - k := by
              have hne : i.val ≠ r₀.val := fun heq' ↦ hi (Fin.ext heq')
              omega
            by_cases h1 : i.val < (m + 1) - p
            · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]
            · rw [ite_eq_right h1, ite_eq_right (mt hiff.mpr h1)]
        simpa only [heq] using hT
      have hslice_ex : ∀ c < L r₀, ∃ C : ℝ,
          HasIteratedSeriesSum (fun tail : Fin m → ℕ ↦ g (Fin.insertNth r₀ c tail))
            (C : EReal) := by
        intro c hc
        obtain ⟨C, hC⟩ := hslices r₀ c hc
        refine ⟨C, ?_⟩
        have heq : (fun tail : Fin m → ℕ ↦ g (Fin.insertNth r₀ c tail)) =
            (fun y : Fin m → ℕ ↦
              u (r₀.insertNth (α := fun _ ↦ ℕ) c fun q ↦
                y q + if q.val < r₀.val then L ⟨q.val, by omega⟩ else 0)) := by
          ext tail
          dsimp only [g]
          congr 1
          ext i
          rcases Fin.eq_self_or_eq_succAbove r₀ i with rfl | ⟨q, rfl⟩
          · have hnot : ¬ r₀.val < (m + 1) - p := by omega
            rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same, ite_eq_right hnot,
              Nat.add_zero]
          · rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
            have hiff : (r₀.succAbove q).val < (m + 1) - p ↔ q.val < r₀.val := by
              rcases lt_or_ge q.castSucc r₀ with hlt | hge
              · rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
                have hq : q.val < r₀.val := hlt
                constructor <;> intro _ <;> omega
              · rw [Fin.succAbove_of_le_castSucc _ _ hge]
                have hq : r₀.val ≤ q.val := hge
                have hsucc : q.succ.val = q.val + 1 := rfl
                rw [hsucc]
                constructor <;> intro _ <;> omega
            by_cases hq : q.val < r₀.val
            · rw [ite_eq_left (hiff.mpr hq), ite_eq_left hq]
              have hfin : (⟨q.val, by omega⟩ : Fin (m + 1)) = r₀.succAbove q := by
                ext; simp [Fin.succAbove_of_castSucc_lt _ _ (show q.castSucc < r₀ from hq)]
              rw [hfin]
            · rw [ite_eq_right (mt hiff.mp hq), ite_eq_right hq]
        simpa only [heq] using hC
      let C_slice : ℕ → ℝ := fun c ↦ if hc : c < L r₀ then Classical.choose (hslice_ex c hc) else 0
      have hC : ∀ c < L r₀, HasIteratedSeriesSum
          (fun tail : Fin m → ℕ ↦ g (Fin.insertNth r₀ c tail)) (C_slice c : EReal) :=
        fun c hc ↦ by
          simp only [C_slice, dite_eq_left hc]
          exact Classical.choose_spec (hslice_ex c hc)
      exact ⟨T + ∑ c ∈ Finset.range (L r₀), C_slice c,
        hasIteratedSeriesSum_eq_sum_lt_add_shift g r₀ (L r₀) T C_slice hT' hC⟩
  obtain ⟨S, hS⟩ := hstep (m + 1) (m + 1) (le_refl _) rfl
  refine ⟨S, ?_⟩
  have heq : (fun z : Fin (m + 1) → ℕ ↦
      u (fun i : Fin (m + 1) ↦ z i + if i.val < (m + 1) - (m + 1) then L i else 0)) = u := by
    ext z; congr 1; ext i
    have hnot : ¬ i.val < (m + 1) - (m + 1) := by omega
    rw [ite_eq_right hnot, Nat.add_zero]
  simpa only [heq] using hS

end Papers.arxiv_1111_1384

end
