module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Venkata Subba Reddy, K. Viswanathan
   Iyer, "Conditional and Unique Coloring of Graphs", arXiv:1106.3456 (v1),
   https://arxiv.org/abs/1106.3456v1. Original paper copyright (c) 2011 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1106_3456.Defs
public import PaperLib.Combinatorics.FailedZeroForcing.KaryTree
public import Mathlib.Combinatorics.SimpleGraph.LineGraph

import PaperLib.Combinatorics.SimpleGraph.Chordal.LineGraphTree
import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection

/-!
# Conditional Chromatic Number of Line Graphs of Complete $k$-ary Trees

Formalizes Theorem 5 (Section 3, `main.tex` lines 122–131) of P. Venkata Subba Reddy and
K. Viswanathan Iyer, "Conditional and Unique Coloring of Graphs" (`arXiv:1106.3456v1`), under
standard Lean axioms:

- `Papers.arxiv_1106_3456.completeKaryTreeOfHeight`: canonical complete `k`-ary tree of height
  `h` on `∑ i ∈ Finset.range (h + 1), k ^ i` vertices in breadth-first heap order.
- `Papers.arxiv_1106_3456.thm5_le_k`: `χ_r(L(T)) = k + 1` for `2 ≤ k`, `2 ≤ h`, `0 < r ≤ k`.
- `Papers.arxiv_1106_3456.thm5_h2_maxDegree`: for `2 ≤ k`, `Δ(L(T)) = 2k - 1` and
  `χ_{2k-1}(L(T)) = 2k` at height `h = 2`.
- `Papers.arxiv_1106_3456.thm5_h2_counterexample`: at `k = 2, h = 2`, `Δ(L(T)) = 3` and
  `χ_3(L(T)) = 4 ≠ 2 * 2 + 1`.
- `Papers.arxiv_1106_3456.thm5_h3_maxDegree`: for `2 ≤ k, 3 ≤ h`, `Δ(L(T)) = 2k` and
  `χ_{2k}(L(T)) = 2k + 1`.

## Source correspondence

- `main.tex` lines 122–131 (Section 3, Theorem 5): `completeKaryTreeOfHeight`, `thm5_le_k`,
  `thm5_h2_counterexample`, `thm5_h2_maxDegree`, `thm5_h3_maxDegree`.

## Formalization Notes

- For `h = 2`, `main.tex` lines 124–130 assert `Δ(L(T)) = 2k` and `χ_Δ(L(T)) = 2k + 1`. In fact,
  every edge of `completeKaryTreeOfHeight k 2` has either the root (degree `k`) or a leaf
  (degree `1`) as an endpoint, so `Δ(L(T)) = 2k - 1` and `χ_Δ(L(T)) = 2k` (`thm5_h2_maxDegree`,
  `thm5_h2_counterexample`); the `2k + 1` formula holds for `3 ≤ h` (`thm5_h3_maxDegree`).
-/

public section

namespace Papers.arxiv_1106_3456

open SimpleGraph

section TreeStructure

/-- The canonical complete `k`-ary tree of height `h`, with
`∑ i ∈ Finset.range (h + 1), k ^ i` vertices in breadth-first heap indexing. -/
def completeKaryTreeOfHeight (k h : ℕ) :
    SimpleGraph (Fin (∑ i ∈ Finset.range (h + 1), k ^ i)) :=
  completeKaryTree k (∑ i ∈ Finset.range (h + 1), k ^ i)

theorem completeKaryTreeOfHeight_def (k h : ℕ) :
    completeKaryTreeOfHeight k h =
      completeKaryTree k (∑ i ∈ Finset.range (h + 1), k ^ i) := by
  rw [completeKaryTreeOfHeight]

@[simp, grind =]
theorem completeKaryTreeOfHeight_adj {k h : ℕ}
    {i j : Fin (∑ i ∈ Finset.range (h + 1), k ^ i)} :
    (completeKaryTreeOfHeight k h).Adj i j ↔
      0 < k ∧ ((0 < j.val ∧ (j.val - 1) / k = i.val) ∨
        (0 < i.val ∧ (i.val - 1) / k = j.val)) := by
  rw [completeKaryTreeOfHeight_def, completeKaryTree_adj]

/-- Decidable adjacency on `completeKaryTreeOfHeight k h`. -/
instance instDecidableRelCompleteKaryTreeOfHeightAdj (k h : ℕ) :
    DecidableRel (completeKaryTreeOfHeight k h).Adj :=
  fun _ _ ↦ decidable_of_iff' _ completeKaryTreeOfHeight_adj

/-- Decidable adjacency on `(completeKaryTreeOfHeight k h).lineGraph`. -/
instance instDecidableRelLineGraphCompleteKaryTreeOfHeightAdj (k h : ℕ) :
    DecidableRel (completeKaryTreeOfHeight k h).lineGraph.Adj :=
  fun _ _ ↦ decidable_of_iff' _ lineGraph_adj_iff_exists

private lemma sum_range_pow_succ_eq (k h : ℕ) :
    ∑ i ∈ Finset.range (h + 1), k ^ i = k * ∑ i ∈ Finset.range h, k ^ i + 1 := by
  rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ pow_succ' k i

private lemma one_le_sum_range_pow (k h : ℕ) :
    1 ≤ ∑ i ∈ Finset.range (h + 1), k ^ i := by
  rw [sum_range_pow_succ_eq]; omega

private lemma one_le_sum_range_pow_of_pos (k : ℕ) {h : ℕ} (hh : 1 ≤ h) :
    1 ≤ ∑ i ∈ Finset.range h, k ^ i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hh
  exact one_le_sum_range_pow k m

private lemma one_lt_sum_range_pow {k h : ℕ} (hk : 1 ≤ k) (hh : 1 ≤ h) :
    1 < ∑ i ∈ Finset.range (h + 1), k ^ i := by
  rw [sum_range_pow_succ_eq]
  have hmul : 1 ≤ k * ∑ i ∈ Finset.range h, k ^ i :=
    Nat.mul_pos hk (one_le_sum_range_pow_of_pos k hh)
  omega

private lemma one_add_le_sum_range_pow {h : ℕ} (k : ℕ) (hh : 2 ≤ h) :
    1 + k ≤ ∑ i ∈ Finset.range h, k ^ i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hh
  rw [show m + 2 = (m + 1) + 1 by omega, sum_range_pow_succ_eq]
  have hmul := Nat.mul_le_mul_left k (one_le_sum_range_pow k m)
  omega

private lemma one_add_add_sq_le_sum_range_pow {k h : ℕ} (hh : 3 ≤ h) :
    1 + k + k ^ 2 ≤ ∑ i ∈ Finset.range h, k ^ i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hh
  rw [show m + 3 = (m + 2) + 1 by omega, sum_range_pow_succ_eq]
  have hmul := Nat.mul_le_mul_left k (one_add_le_sum_range_pow k (h := m + 2) (by omega))
  rw [Nat.mul_add, mul_one] at hmul
  rw [sq]
  omega

/-- Geometric-sum identity `(∑ i ∈ range (h + 1), k ^ i) * (k - 1) = k ^ (h + 1) - 1`. -/
theorem sum_range_pow_mul_sub_one (k h : ℕ) (hk : 1 ≤ k) :
    (∑ i ∈ Finset.range (h + 1), k ^ i) * (k - 1) = k ^ (h + 1) - 1 := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Finset.sum_range_succ, Nat.add_mul, ih]
    have hpow : 1 ≤ k ^ (h + 1) := Nat.one_le_pow _ _ hk
    have hmul : k ^ (h + 1) * (k - 1) = k ^ (h + 1 + 1) - k ^ (h + 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ k (h + 1)]
    have hle : k ^ (h + 1) ≤ k ^ (h + 1 + 1) := Nat.pow_le_pow_right hk (by omega)
    omega

/-- For `1 ≤ k`, `completeKaryTreeOfHeight k h` is a tree. -/
theorem isTree_completeKaryTreeOfHeight {k h : ℕ} (hk : 1 ≤ k) :
    (completeKaryTreeOfHeight k h).IsTree := by
  rw [completeKaryTreeOfHeight_def]
  exact isTree_completeKaryTree hk (one_le_sum_range_pow k h)

/-- Edge count of `completeKaryTreeOfHeight k h` (for `1 ≤ k`). -/
theorem card_edgeFinset_completeKaryTreeOfHeight {k h : ℕ} (hk : 1 ≤ k) :
    (completeKaryTreeOfHeight k h).edgeFinset.card = k * ∑ i ∈ Finset.range h, k ^ i := by
  have hcard := (isTree_completeKaryTreeOfHeight (h := h) hk).card_edgeFinset
  have hsum := sum_range_pow_succ_eq k h
  rw [Fintype.card_fin] at hcard
  omega

private lemma adj_zero_one {k h : ℕ} (hk : 1 ≤ k) (hh : 1 ≤ h) :
    (completeKaryTreeOfHeight k h).Adj
      ⟨0, one_le_sum_range_pow k h⟩ ⟨1, one_lt_sum_range_pow hk hh⟩ :=
  completeKaryTreeOfHeight_adj.mpr ⟨hk, Or.inl ⟨by simp, by simp⟩⟩

private lemma nonempty_edgeSet_of_pos {k h : ℕ} (hk : 1 ≤ k) (hh : 1 ≤ h) :
    Nonempty (completeKaryTreeOfHeight k h).edgeSet :=
  ⟨⟨s(⟨0, one_le_sum_range_pow k h⟩, ⟨1, one_lt_sum_range_pow hk hh⟩), adj_zero_one hk hh⟩⟩

private lemma pos_and_div_eq_iff {k u v : ℕ} (hk : 0 < k) :
    (0 < v ∧ (v - 1) / k = u) ↔ u * k + 1 ≤ v ∧ v < u * k + 1 + k := by
  constructor
  · rintro ⟨hv, hdiv⟩
    have hmod := Nat.div_add_mod (v - 1) k
    have hlt := Nat.mod_lt (v - 1) hk
    rw [hdiv, Nat.mul_comm] at hmod
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨by omega, ?_⟩
    have hsub : v - 1 = k * u + (v - 1 - u * k) := by rw [Nat.mul_comm]; omega
    rw [hsub, Nat.mul_add_div hk, Nat.div_eq_of_lt (by omega), add_zero]

private lemma div_lt_of_lt_mul_add_one {k M u : ℕ} (hu0 : 0 < u) (hu : u < k * M + 1) :
    (u - 1) / k < M :=
  Nat.div_lt_of_lt_mul (by omega)

private lemma div_lt_self_of_pos {k u : ℕ} (hu : 0 < u) : (u - 1) / k < u :=
  lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.sub_lt hu Nat.one_pos)

private lemma image_neighborFinset_val_internal {k h : ℕ} (hk : 1 ≤ k)
    {u : Fin (∑ i ∈ Finset.range (h + 1), k ^ i)}
    (hu : u.val < ∑ i ∈ Finset.range h, k ^ i) :
    ((completeKaryTreeOfHeight k h).neighborFinset u).image Fin.val =
      (if 0 < u.val then {(u.val - 1) / k} else ∅) ∪
        Finset.Ico (u.val * k + 1) (u.val * k + 1 + k) := by
  ext m
  simp only [Finset.mem_image, mem_neighborFinset, completeKaryTreeOfHeight_adj,
    Finset.mem_union, Finset.mem_Ico]
  constructor
  · rintro ⟨v, ⟨_, ⟨hv, hdiv⟩ | ⟨hu0, hdiv⟩⟩, rfl⟩
    · exact Or.inr ((pos_and_div_eq_iff (by omega)).mp ⟨hv, hdiv⟩)
    · exact Or.inl (by simp [hu0, hdiv])
  · rintro (hm | hm)
    · split_ifs at hm with hu0
      · rw [Finset.mem_singleton] at hm
        refine ⟨⟨m, hm ▸ (div_lt_self_of_pos hu0).trans u.isLt⟩,
          ⟨hk, Or.inr ⟨hu0, hm.symm⟩⟩, rfl⟩
      · exact (Finset.notMem_empty m hm).elim
    · have hmN : m < ∑ i ∈ Finset.range (h + 1), k ^ i := by
        rw [sum_range_pow_succ_eq]
        have hmul := Nat.mul_le_mul_left k hu
        rw [Nat.mul_add_one, Nat.mul_comm k u.val] at hmul
        omega
      exact ⟨⟨m, hmN⟩, ⟨hk, Or.inl ((pos_and_div_eq_iff (by omega)).mpr hm)⟩, rfl⟩

private lemma degree_completeKaryTreeOfHeight_zero {k h : ℕ} (hk : 1 ≤ k) (hh : 1 ≤ h) :
    (completeKaryTreeOfHeight k h).degree ⟨0, one_le_sum_range_pow k h⟩ = k := by
  have h0M : (⟨0, one_le_sum_range_pow k h⟩ :
      Fin (∑ i ∈ Finset.range (h + 1), k ^ i)).val < ∑ i ∈ Finset.range h, k ^ i :=
    one_le_sum_range_pow_of_pos k hh
  rw [← card_neighborFinset_eq_degree, ← Finset.card_image_of_injective _ Fin.val_injective,
    image_neighborFinset_val_internal hk h0M]
  simp [Nat.card_Ico]

private lemma degree_completeKaryTreeOfHeight_internal {k h : ℕ} (hk : 1 ≤ k)
    {u : Fin (∑ i ∈ Finset.range (h + 1), k ^ i)}
    (hu0 : 0 < u.val) (huM : u.val < ∑ i ∈ Finset.range h, k ^ i) :
    (completeKaryTreeOfHeight k h).degree u = k + 1 := by
  rw [← card_neighborFinset_eq_degree, ← Finset.card_image_of_injective _ Fin.val_injective,
    image_neighborFinset_val_internal hk huM]
  simp only [hu0, ↓reduceIte, Finset.singleton_union]
  have hnot : (u.val - 1) / k ∉ Finset.Ico (u.val * k + 1) (u.val * k + 1 + k) := by
    rw [Finset.mem_Ico]
    have := div_lt_self_of_pos (k := k) hu0
    have := Nat.le_mul_of_pos_right u.val (by omega : 0 < k)
    omega
  rw [Finset.card_insert_of_notMem hnot, Nat.card_Ico]
  omega

private lemma degree_completeKaryTreeOfHeight_leaf {k h : ℕ} (hk : 1 ≤ k) (hh : 1 ≤ h)
    {u : Fin (∑ i ∈ Finset.range (h + 1), k ^ i)}
    (huM : ∑ i ∈ Finset.range h, k ^ i ≤ u.val) :
    (completeKaryTreeOfHeight k h).degree u = 1 := by
  have hM := one_le_sum_range_pow_of_pos k hh
  have hu0 : 0 < u.val := by omega
  have hnb : (completeKaryTreeOfHeight k h).neighborFinset u =
      {⟨(u.val - 1) / k, (div_lt_self_of_pos hu0).trans u.isLt⟩} := by
    ext v
    simp only [mem_neighborFinset, completeKaryTreeOfHeight_adj, Finset.mem_singleton,
      Fin.ext_iff]
    constructor
    · rintro ⟨_, ⟨hv, hdiv⟩ | ⟨_, hdiv⟩⟩
      · have h1 := (pos_and_div_eq_iff (by omega)).mp ⟨hv, hdiv⟩
        have hmul := Nat.mul_le_mul_right k huM
        rw [Nat.mul_comm _ k] at hmul
        have hvN := v.isLt
        have hsum := sum_range_pow_succ_eq k h
        omega
      · exact hdiv.symm
    · intro hval
      exact ⟨hk, Or.inr ⟨hu0, hval.symm⟩⟩
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_singleton]

private lemma degree_completeKaryTreeOfHeight_le {k h : ℕ} (hk : 1 ≤ k) (hh : 1 ≤ h)
    (u : Fin (∑ i ∈ Finset.range (h + 1), k ^ i)) :
    (completeKaryTreeOfHeight k h).degree u ≤ k + 1 := by
  by_cases hu0 : u.val = 0
  · have hu_eq : u = ⟨0, one_le_sum_range_pow k h⟩ := Fin.ext hu0
    rw [hu_eq, degree_completeKaryTreeOfHeight_zero hk hh]; omega
  · by_cases huM : u.val < ∑ i ∈ Finset.range h, k ^ i
    · rw [degree_completeKaryTreeOfHeight_internal hk (Nat.pos_of_ne_zero hu0) huM]
    · rw [degree_completeKaryTreeOfHeight_leaf hk hh (Nat.le_of_not_lt huM)]; omega

/-- Maximum vertex degree of `completeKaryTreeOfHeight k h` for `1 ≤ k`, `2 ≤ h`. -/
theorem maxDegree_completeKaryTreeOfHeight {k h : ℕ} (hk : 1 ≤ k) (hh : 2 ≤ h) :
    (completeKaryTreeOfHeight k h).maxDegree = k + 1 := by
  have hh1 : 1 ≤ h := by omega
  have h1M : 1 < ∑ i ∈ Finset.range h, k ^ i := by
    have := one_add_le_sum_range_pow k hh; omega
  have h1N := one_lt_sum_range_pow hk hh1
  refine le_antisymm ?_ ?_
  · exact SimpleGraph.maxDegree_le_of_forall_degree_le _ (k + 1)
      (degree_completeKaryTreeOfHeight_le hk hh1)
  · have hdeg := degree_completeKaryTreeOfHeight_internal hk (u := ⟨1, h1N⟩) (by simp) h1M
    exact hdeg ▸ SimpleGraph.degree_le_maxDegree (completeKaryTreeOfHeight k h) ⟨1, h1N⟩

/-- Clique number of `(completeKaryTreeOfHeight k h).lineGraph` (`1 ≤ k`, `2 ≤ h`). -/
theorem cliqueNum_lineGraph_completeKaryTreeOfHeight {k h : ℕ} (hk : 1 ≤ k) (hh : 2 ≤ h) :
    (completeKaryTreeOfHeight k h).lineGraph.cliqueNum = k + 1 := by
  rw [(isTree_completeKaryTreeOfHeight hk).cliqueNum_lineGraph,
    maxDegree_completeKaryTreeOfHeight hk hh]

/-- Chromatic number of `(completeKaryTreeOfHeight k h).lineGraph` (`1 ≤ k`, `2 ≤ h`). -/
theorem chromaticNumber_lineGraph_completeKaryTreeOfHeight {k h : ℕ} (hk : 1 ≤ k) (hh : 2 ≤ h) :
    (completeKaryTreeOfHeight k h).lineGraph.chromaticNumber = k + 1 := by
  rw [(isTree_completeKaryTreeOfHeight hk).isChordal_lineGraph.chromaticNumber_eq_cliqueNum,
    cliqueNum_lineGraph_completeKaryTreeOfHeight hk hh, Nat.cast_add, Nat.cast_one]

end TreeStructure

section SmallOrder

private lemma exists_internal_of_parent {k h : ℕ} (hk : 1 ≤ k) (hh : 2 ≤ h)
    {p c : Fin (∑ i ∈ Finset.range (h + 1), k ^ i)}
    (hc : 0 < c.val) (hdiv : (c.val - 1) / k = p.val) :
    ∃ w, (w = p ∨ w = c) ∧ (completeKaryTreeOfHeight k h).degree w = k + 1 := by
  have hN := sum_range_pow_succ_eq k h
  have hM := one_add_le_sum_range_pow k hh
  by_cases hp0 : p.val = 0
  · have := (pos_and_div_eq_iff (by omega)).mp ⟨hc, hdiv.trans hp0⟩
    exact ⟨c, Or.inr rfl, degree_completeKaryTreeOfHeight_internal hk hc (by omega)⟩
  · have hpM : p.val < ∑ i ∈ Finset.range h, k ^ i :=
      hdiv ▸ div_lt_of_lt_mul_add_one hc (hN ▸ c.isLt)
    exact ⟨p, Or.inl rfl,
      degree_completeKaryTreeOfHeight_internal hk (Nat.pos_of_ne_zero hp0) hpM⟩

private lemma exists_internal_endpoint {k h : ℕ} (hk : 1 ≤ k) (hh : 2 ≤ h)
    (e : (completeKaryTreeOfHeight k h).edgeSet) :
    ∃ w : Fin (∑ i ∈ Finset.range (h + 1), k ^ i),
      w ∈ (e.1 : Sym2 _) ∧ (completeKaryTreeOfHeight k h).degree w = k + 1 := by
  rcases e with ⟨⟨a, b⟩, he⟩
  change (completeKaryTreeOfHeight k h).Adj a b at he
  rcases completeKaryTreeOfHeight_adj.mp he with ⟨_, ⟨hb, hdiv⟩ | ⟨ha, hdiv⟩⟩
  · obtain ⟨w, hwa | hwb, hd⟩ := exists_internal_of_parent hk hh hb hdiv
    · exact ⟨w, hwa ▸ Sym2.mem_mk_left a b, hd⟩
    · exact ⟨w, hwb ▸ Sym2.mem_mk_right a b, hd⟩
  · obtain ⟨w, hwb | hwa, hd⟩ := exists_internal_of_parent hk hh ha hdiv
    · exact ⟨w, hwb ▸ Sym2.mem_mk_right a b, hd⟩
    · exact ⟨w, hwa ▸ Sym2.mem_mk_left a b, hd⟩

/-- For `2 ≤ k`, `2 ≤ h`, and `0 < r ≤ k`, the `r`-th order conditional chromatic number of the
line graph of `completeKaryTreeOfHeight k h` equals `k + 1`. -/
theorem thm5_le_k {k h r : ℕ} (hk : 2 ≤ k) (hh : 2 ≤ h) (hr0 : 0 < r) (hrk : r ≤ k) :
    condChromaticNumber (completeKaryTreeOfHeight k h).lineGraph r = k + 1 := by
  classical
  have hk1 : 1 ≤ k := by omega
  have := nonempty_edgeSet_of_pos hk1 (by omega : 1 ≤ h)
  rw [condChromaticNumber_eq_rDynamicChromaticNumber hr0]
  refine le_antisymm ?_ ?_
  · rw [show (k : ℕ∞) + 1 = ((k + 1 : ℕ) : ℕ∞) by norm_cast, rDynamicChromaticNumber_le_iff]
    have hchi : (completeKaryTreeOfHeight k h).lineGraph.chromaticNumber ≤
        ((k + 1 : ℕ) : ℕ∞) := by
      rw [chromaticNumber_lineGraph_completeKaryTreeOfHeight hk1 hh]; norm_cast
    obtain ⟨c⟩ := chromaticNumber_le_iff_colorable.mp hchi
    refine rDynamicColorable_iff.mpr
      ⟨c, isRDynamicColoring_iff_card_image.mpr ⟨c.isProperColoring, fun e ↦ ?_⟩⟩
    obtain ⟨w, hwe, hwdeg⟩ := exists_internal_endpoint hk1 hh e
    let S := ((completeKaryTreeOfHeight k h).incidentEdgeSetFinset w).erase e
    have hsub : S ⊆ (completeKaryTreeOfHeight k h).lineGraph.neighborFinset e := fun f hf ↦ by
      rw [Finset.mem_erase, mem_incidentEdgeSetFinset_iff] at hf
      rw [mem_neighborFinset, lineGraph_adj_iff_exists]
      exact ⟨hf.1.symm, w, hwe, hf.2⟩
    have hinj : Set.InjOn c (S : Set (completeKaryTreeOfHeight k h).edgeSet) :=
        fun f₁ hf₁ f₂ hf₂ hEq ↦ by
      by_contra hne
      rw [Finset.mem_coe, Finset.mem_erase, mem_incidentEdgeSetFinset_iff] at hf₁ hf₂
      exact c.valid (lineGraph_adj_iff_exists.mpr ⟨hne, w, hf₁.2, hf₂.2⟩) hEq
    have hcard_S : S.card = k := by
      rw [Finset.card_erase_of_mem (mem_incidentEdgeSetFinset_iff.mpr hwe),
        card_incidentEdgeSetFinset_eq_degree, hwdeg]
      omega
    calc min r ((completeKaryTreeOfHeight k h).lineGraph.degree e)
        ≤ r := min_le_left _ _
      _ ≤ k := hrk
      _ = S.card := hcard_S.symm
      _ = (S.image c).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (((completeKaryTreeOfHeight k h).lineGraph.neighborFinset e).image c).card :=
        Finset.card_le_card (Finset.image_subset_image hsub)
  · calc (k : ℕ∞) + 1 = (completeKaryTreeOfHeight k h).lineGraph.chromaticNumber :=
          (chromaticNumber_lineGraph_completeKaryTreeOfHeight hk1 hh).symm
      _ ≤ (completeKaryTreeOfHeight k h).lineGraph.rDynamicChromaticNumber r :=
          chromaticNumber_le_rDynamicChromaticNumber _ r

end SmallOrder

section MaxDegreeAndGreedy

private lemma degree_lineGraph_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype G.edgeSet] [DecidableRel G.lineGraph.Adj]
    {x y : V} (hxy : G.Adj x y) :
    G.lineGraph.degree ⟨s(x, y), hxy⟩ = G.degree x + G.degree y - 2 := by
  classical
  let e : G.edgeSet := ⟨s(x, y), hxy⟩
  have hnb : G.lineGraph.neighborFinset e =
      (G.incidentEdgeSetFinset x).erase e ∪ (G.incidentEdgeSetFinset y).erase e := by
    ext f
    simp only [mem_neighborFinset, lineGraph_adj_iff_exists, Finset.mem_union, Finset.mem_erase,
      mem_incidentEdgeSetFinset_iff]
    constructor
    · rintro ⟨hne, z, hze, hzf⟩
      rcases Sym2.mem_iff.mp hze with rfl | rfl
      · exact Or.inl ⟨hne.symm, hzf⟩
      · exact Or.inr ⟨hne.symm, hzf⟩
    · rintro (⟨hne, hxf⟩ | ⟨hne, hyf⟩)
      · exact ⟨hne.symm, x, Sym2.mem_mk_left x y, hxf⟩
      · exact ⟨hne.symm, y, Sym2.mem_mk_right x y, hyf⟩
  have hdisj : Disjoint ((G.incidentEdgeSetFinset x).erase e)
      ((G.incidentEdgeSetFinset y).erase e) := by
    rw [Finset.disjoint_left]
    intro f hfx hfy
    rw [Finset.mem_erase, mem_incidentEdgeSetFinset_iff] at hfx hfy
    exact hfx.1 (Subtype.ext ((Sym2.mem_and_mem_iff hxy.ne).mp ⟨hfx.2, hfy.2⟩))
  have hx_mem : e ∈ G.incidentEdgeSetFinset x :=
    mem_incidentEdgeSetFinset_iff.mpr (Sym2.mem_mk_left x y)
  have hy_mem : e ∈ G.incidentEdgeSetFinset y :=
    mem_incidentEdgeSetFinset_iff.mpr (Sym2.mem_mk_right x y)
  have hx_pos : 1 ≤ G.degree x :=
    card_incidentEdgeSetFinset_eq_degree G x ▸ Finset.card_pos.mpr ⟨e, hx_mem⟩
  have hy_pos : 1 ≤ G.degree y :=
    card_incidentEdgeSetFinset_eq_degree G y ▸ Finset.card_pos.mpr ⟨e, hy_mem⟩
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_union_of_disjoint hdisj,
    Finset.card_erase_of_mem hx_mem, Finset.card_erase_of_mem hy_mem,
    card_incidentEdgeSetFinset_eq_degree, card_incidentEdgeSetFinset_eq_degree]
  omega

private def childVal {k h : ℕ} (e : (completeKaryTreeOfHeight k h).edgeSet) : ℕ :=
  Sym2.lift ⟨fun (a b : Fin (∑ i ∈ Finset.range (h + 1), k ^ i)) ↦ max a.val b.val,
    fun a b ↦ max_comm a.val b.val⟩ e.1

private lemma childVal_pos_and_lt {k h : ℕ} (e : (completeKaryTreeOfHeight k h).edgeSet) :
    0 < childVal e ∧ childVal e < ∑ i ∈ Finset.range (h + 1), k ^ i := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ a b =>
    change (completeKaryTreeOfHeight k h).Adj a b at he
    change 0 < max a.val b.val ∧ max a.val b.val < ∑ i ∈ Finset.range (h + 1), k ^ i
    rcases completeKaryTreeOfHeight_adj.mp he with ⟨_, ⟨hb, hdiv⟩ | ⟨ha, hdiv⟩⟩
    · rw [max_eq_right (hdiv ▸ div_lt_self_of_pos hb).le]; exact ⟨hb, b.isLt⟩
    · rw [max_eq_left (hdiv ▸ div_lt_self_of_pos ha).le]; exact ⟨ha, a.isLt⟩

private lemma edge_eq_parent_childVal {k h : ℕ}
    (e : (completeKaryTreeOfHeight k h).edgeSet) :
    e.1 = s(⟨(childVal e - 1) / k,
      (div_lt_self_of_pos (childVal_pos_and_lt e).1).trans (childVal_pos_and_lt e).2⟩,
      ⟨childVal e, (childVal_pos_and_lt e).2⟩) := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ a b =>
    change (completeKaryTreeOfHeight k h).Adj a b at he
    have hval : childVal ⟨s(a, b), he⟩ = max a.val b.val := rfl
    rcases completeKaryTreeOfHeight_adj.mp he with ⟨_, ⟨hb, hdiv⟩ | ⟨ha, hdiv⟩⟩
    · have hm : max a.val b.val = b.val := max_eq_right (hdiv ▸ div_lt_self_of_pos hb).le
      refine Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext ?_, Fin.ext ?_⟩)
      · dsimp only; rw [hval, hm]; exact hdiv.symm
      · dsimp only; rw [hval, hm]
    · have hm : max a.val b.val = a.val := max_eq_left (hdiv ▸ div_lt_self_of_pos ha).le
      refine Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext ?_, Fin.ext ?_⟩)
      · dsimp only; rw [hval, hm]
      · dsimp only; rw [hval, hm]; exact hdiv.symm

private lemma childVal_injective {k h : ℕ} :
    Function.Injective (childVal (k := k) (h := h)) := fun e₁ e₂ hEq ↦ by
  apply Subtype.ext
  rw [edge_eq_parent_childVal e₁, edge_eq_parent_childVal e₂]
  refine Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext ?_, Fin.ext hEq⟩)
  dsimp only; rw [hEq]

private abbrev parentIdx (k u : ℕ) : ℕ := (u - 1) / k

private lemma parentIdx_bounds {k u : ℕ} (hk : 0 < k) (hu : 0 < u) :
    parentIdx k u * k + 1 ≤ u ∧ u < parentIdx k u * k + 1 + k :=
  (pos_and_div_eq_iff hk).mp ⟨hu, rfl⟩

private lemma mem_Ico_parentIdx {k u : ℕ} (hk : 0 < k) (hu : 0 < u) :
    u ∈ Finset.Ico (parentIdx k u * k + 1) (parentIdx k u * k + k + 1) := by
  rw [Finset.mem_Ico]; have := parentIdx_bounds hk hu; omega

private def forbIdx (k u : ℕ) : Finset ℕ :=
  let p := parentIdx k u
  let pp := parentIdx k p
  let sib := (Finset.Ico (p * k + 1) (p * k + k + 1)).erase u
  let par : Finset ℕ := if 0 < p then {p} else ∅
  let aunt : Finset ℕ :=
    if 0 < p then (Finset.Ico (pp * k + 1) (pp * k + k + 1)).erase p else ∅
  let gpar : Finset ℕ := if 0 < pp then {pp} else ∅
  (sib ∪ par ∪ aunt ∪ gpar).filter (fun v ↦ 0 < v ∧ v < u)

private lemma mem_forbIdx_lt {k u v : ℕ} (hv : v ∈ forbIdx k u) : v < u := by
  rw [forbIdx] at hv; exact (Finset.mem_filter.mp hv).2.2

private lemma card_forbIdx_le_ite {k u : ℕ} (hk : 1 ≤ k) (hu : 0 < u) :
    (forbIdx k u).card ≤ if parentIdx k (parentIdx k u) = 0 then 2 * k - 1 else 2 * k := by
  let p := parentIdx k u
  let pp := parentIdx k p
  let sib := (Finset.Ico (p * k + 1) (p * k + k + 1)).erase u
  let par : Finset ℕ := if 0 < p then {p} else ∅
  let aunt : Finset ℕ :=
    if 0 < p then (Finset.Ico (pp * k + 1) (pp * k + k + 1)).erase p else ∅
  let gpar : Finset ℕ := if 0 < pp then {pp} else ∅
  change ((sib ∪ par ∪ aunt ∪ gpar).filter (fun v ↦ 0 < v ∧ v < u)).card ≤ _
  have hsib : sib.card = k - 1 := by
    rw [Finset.card_erase_of_mem (mem_Ico_parentIdx (by omega) hu), Nat.card_Ico]; omega
  have hpar : par.card ≤ 1 := by dsimp only [par]; split_ifs <;> simp
  have haunt : aunt.card ≤ k - 1 := by
    dsimp only [aunt]
    split_ifs with hp
    · rw [Finset.card_erase_of_mem (mem_Ico_parentIdx (by omega) hp), Nat.card_Ico]; omega
    · simp
  have h1 := Finset.card_filter_le (sib ∪ par ∪ aunt ∪ gpar) (fun v ↦ 0 < v ∧ v < u)
  have h2 := Finset.card_union_le (sib ∪ par ∪ aunt) gpar
  have h3 := Finset.card_union_le (sib ∪ par) aunt
  have h4 := Finset.card_union_le sib par
  split_ifs with hpp
  · have hgpar : gpar.card = 0 := by dsimp only [gpar]; simp [pp, p, hpp]
    omega
  · have hgpar : gpar.card ≤ 1 := by dsimp only [gpar]; split_ifs <;> simp
    omega

private lemma adj_rel_childVal {k h : ℕ}
    {e₁ e₂ : (completeKaryTreeOfHeight k h).edgeSet}
    (hadj : (completeKaryTreeOfHeight k h).lineGraph.Adj e₁ e₂) :
    childVal e₁ ≠ childVal e₂ ∧
      (parentIdx k (childVal e₁) = parentIdx k (childVal e₂) ∨
       parentIdx k (childVal e₁) = childVal e₂ ∨
       childVal e₁ = parentIdx k (childVal e₂)) := by
  obtain ⟨hne, z, hz₁, hz₂⟩ := lineGraph_adj_iff_exists.mp hadj
  have hne_val : childVal e₁ ≠ childVal e₂ := fun hEq ↦ hne (childVal_injective hEq)
  refine ⟨hne_val, ?_⟩
  rw [edge_eq_parent_childVal e₁] at hz₁
  rw [edge_eq_parent_childVal e₂] at hz₂
  rcases Sym2.mem_iff.mp hz₁ with hz₁ | hz₁ <;>
    rcases Sym2.mem_iff.mp hz₂ with hz₂ | hz₂ <;>
    have hzz := congrArg Fin.val (hz₁.symm.trans hz₂)
  · exact Or.inl hzz
  · exact Or.inr (Or.inl hzz)
  · exact Or.inr (Or.inr hzz)
  · exact (hne_val hzz).elim

private lemma mem_forbIdx_of_parent_eq {k u v : ℕ} (hk : 1 ≤ k)
    (hv0 : 0 < v) (hvu : v < u) (hpar : parentIdx k v = parentIdx k u) : v ∈ forbIdx k u := by
  have := (pos_and_div_eq_iff (by omega)).mp ⟨hv0, hpar⟩
  rw [forbIdx, Finset.mem_filter]
  exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_erase.mpr ⟨hvu.ne, Finset.mem_Ico.mpr (by omega)⟩))), hv0, hvu⟩

private lemma mem_forbIdx_of_eq_parent {k u v : ℕ}
    (hv0 : 0 < v) (hvu : v < u) (hpar : v = parentIdx k u) : v ∈ forbIdx k u := by
  rw [forbIdx, Finset.mem_filter]
  refine ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_)),
    hv0, hvu⟩
  have hp0 : 0 < parentIdx k u := hpar ▸ hv0
  simp [hp0, hpar]

private lemma mem_forbIdx_of_aunt {k u v : ℕ} (hk : 1 ≤ k)
    (hv0 : 0 < v) (hvu : v < u) (hp0 : 0 < parentIdx k u) (hne : v ≠ parentIdx k u)
    (hpar : parentIdx k v = parentIdx k (parentIdx k u)) : v ∈ forbIdx k u := by
  have := (pos_and_div_eq_iff (by omega)).mp ⟨hv0, hpar⟩
  rw [forbIdx, Finset.mem_filter]
  refine ⟨Finset.mem_union_left _ (Finset.mem_union_right _ ?_), hv0, hvu⟩
  simp only [hp0, ↓reduceIte, Finset.mem_erase, Finset.mem_Ico]
  exact ⟨hne, by omega⟩

private lemma mem_forbIdx_of_gpar {k u v : ℕ}
    (hv0 : 0 < v) (hvu : v < u) (hpar : v = parentIdx k (parentIdx k u)) : v ∈ forbIdx k u := by
  rw [forbIdx, Finset.mem_filter]
  refine ⟨Finset.mem_union_right _ ?_, hv0, hvu⟩
  have hpp0 : 0 < parentIdx k (parentIdx k u) := hpar ▸ hv0
  simp [hpp0, hpar]

private lemma child_lt_sibling_lt_absurd {k v w u : ℕ} (hk : 1 ≤ k)
    (hv0 : 0 < v) (hw0 : 0 < w) (hvw : parentIdx k v = w)
    (hwu : parentIdx k w = parentIdx k u) (hvu : v < u) : False := by
  have hlt_wu : parentIdx k u < w := hwu ▸ div_lt_self_of_pos hw0
  have hu_ub := parentIdx_bounds (k := k) (by omega) (hv0.trans hvu)
  have hv_lb := (pos_and_div_eq_iff (k := k) (by omega)).mp ⟨hv0, hvw⟩
  have hmul := Nat.mul_le_mul_right k hlt_wu
  rw [Nat.add_one_mul] at hmul
  omega

private lemma mem_forbIdx_of_dist_le_two {k h : ℕ} (hk : 1 ≤ k)
    {e₁ e₂ : (completeKaryTreeOfHeight k h).edgeSet} (hlt : childVal e₁ < childVal e₂)
    (hdist : (completeKaryTreeOfHeight k h).lineGraph.Adj e₁ e₂ ∨
      ∃ e₃, (completeKaryTreeOfHeight k h).lineGraph.Adj e₁ e₃ ∧
        (completeKaryTreeOfHeight k h).lineGraph.Adj e₃ e₂) :
    childVal e₁ ∈ forbIdx k (childVal e₂) := by
  have hv0 : 0 < childVal e₁ := (childVal_pos_and_lt e₁).1
  rcases hdist with hadj | ⟨e₃, h₁₃, h₃₂⟩
  · rcases (adj_rel_childVal hadj).2 with hpar | hvp | hpu
    · exact mem_forbIdx_of_parent_eq hk hv0 hlt hpar
    · exact absurd (hvp ▸ div_lt_self_of_pos (k := k) hv0) (lt_asymm hlt)
    · exact mem_forbIdx_of_eq_parent hv0 hlt hpu
  · obtain ⟨hne₁₃, hrel₁⟩ := adj_rel_childVal h₁₃
    obtain ⟨_, hrel₂⟩ := adj_rel_childVal h₃₂
    have hw0 : 0 < childVal e₃ := (childVal_pos_and_lt e₃).1
    rcases hrel₁ with h1 | h1 | h1 <;> rcases hrel₂ with h2 | h2 | h2
    · exact mem_forbIdx_of_parent_eq hk hv0 hlt (h1.trans h2)
    · exact absurd ((h1.trans h2) ▸ div_lt_self_of_pos (k := k) hv0) (lt_asymm hlt)
    · exact mem_forbIdx_of_aunt hk hv0 hlt (h2 ▸ hw0) (h2 ▸ hne₁₃) (h1.trans (congrArg _ h2))
    · exact (child_lt_sibling_lt_absurd hk hv0 hw0 h1 h2 hlt).elim
    · have hw' : parentIdx k (childVal e₃) < childVal e₃ := div_lt_self_of_pos hw0
      have hv' : parentIdx k (childVal e₁) < childVal e₁ := div_lt_self_of_pos hv0
      exact absurd ((h2 ▸ hw').trans (h1 ▸ hv')) (lt_asymm hlt)
    · exact mem_forbIdx_of_parent_eq hk hv0 hlt (h1.trans h2)
    · exact mem_forbIdx_of_eq_parent hv0 hlt (h1.trans h2)
    · exact (hlt.ne (h1.trans h2)).elim
    · exact mem_forbIdx_of_gpar hv0 hlt (h1.trans (congrArg _ h2))

private def greedyColor (k C : ℕ) (hC : 0 < C) : ℕ → Fin C
  | u =>
    let used : Finset (Fin C) :=
      (forbIdx k u).attach.image fun ⟨v, hv⟩ ↦
        have : v < u := mem_forbIdx_lt hv
        greedyColor k C hC v
    if hne : (Finset.univ \ used).Nonempty then (Finset.univ \ used).min' hne else ⟨0, hC⟩
termination_by u => u

private lemma greedyColor_ne_of_mem_forbIdx {k C : ℕ} (hC : 0 < C) {u v : ℕ}
    (hcard : (forbIdx k u).card < C) (hv : v ∈ forbIdx k u) :
    greedyColor k C hC v ≠ greedyColor k C hC u := by
  conv_rhs => rw [greedyColor]
  let used : Finset (Fin C) :=
    (forbIdx k u).attach.image fun ⟨w, hw⟩ ↦
      have : w < u := mem_forbIdx_lt hw
      greedyColor k C hC w
  have hlt : used.card < (Finset.univ : Finset (Fin C)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact (Finset.card_image_le.trans (by rw [Finset.card_attach])).trans_lt hcard
  have hne : (Finset.univ \ used).Nonempty :=
    Finset.sdiff_nonempty.mpr fun hsub ↦ by have := Finset.card_le_card hsub; omega
  split_ifs with hne'
  · intro hEq
    exact (Finset.mem_sdiff.mp (Finset.min'_mem _ hne')).2
      (Finset.mem_image.mpr ⟨⟨v, hv⟩, Finset.mem_attach _ _, hEq⟩)
  · exact (hne' hne).elim

private lemma rDynamicColorable_of_greedyColor {k h C : ℕ} (hk : 1 ≤ k) (hC : 0 < C)
    (hbound : ∀ e : (completeKaryTreeOfHeight k h).edgeSet, (forbIdx k (childVal e)).card < C)
    (r : ℕ) : (completeKaryTreeOfHeight k h).lineGraph.RDynamicColorable r C := by
  classical
  let col : (completeKaryTreeOfHeight k h).edgeSet → Fin C :=
    fun e ↦ greedyColor k C hC (childVal e)
  have hdist2 : ∀ e₁ e₂ : (completeKaryTreeOfHeight k h).edgeSet, e₁ ≠ e₂ →
      ((completeKaryTreeOfHeight k h).lineGraph.Adj e₁ e₂ ∨
        ∃ e₃, (completeKaryTreeOfHeight k h).lineGraph.Adj e₁ e₃ ∧
          (completeKaryTreeOfHeight k h).lineGraph.Adj e₃ e₂) → col e₁ ≠ col e₂ := by
    intro e₁ e₂ hne hdist
    rcases lt_or_gt_of_ne (fun hEq ↦ hne (childVal_injective hEq)) with hlt | hlt
    · exact greedyColor_ne_of_mem_forbIdx hC (hbound e₂) (mem_forbIdx_of_dist_le_two hk hlt hdist)
    · have hdist' : (completeKaryTreeOfHeight k h).lineGraph.Adj e₂ e₁ ∨
          ∃ e₃, (completeKaryTreeOfHeight k h).lineGraph.Adj e₂ e₃ ∧
            (completeKaryTreeOfHeight k h).lineGraph.Adj e₃ e₁ := by
        rcases hdist with hadj | ⟨e₃, h₁₃, h₃₂⟩
        · exact Or.inl hadj.symm
        · exact Or.inr ⟨e₃, h₃₂.symm, h₁₃.symm⟩
      exact (greedyColor_ne_of_mem_forbIdx hC (hbound e₁)
        (mem_forbIdx_of_dist_le_two hk hlt hdist')).symm
  refine rDynamicColorable_iff.mpr ⟨col, isRDynamicColoring_iff_card_image.mpr
    ⟨fun e₁ e₂ hadj ↦ hdist2 e₁ e₂ hadj.ne (Or.inl hadj), fun e ↦ ?_⟩⟩
  have hinj : Set.InjOn col ((completeKaryTreeOfHeight k h).lineGraph.neighborFinset e :
      Set (completeKaryTreeOfHeight k h).edgeSet) := fun f₁ hf₁ f₂ hf₂ hEq ↦ by
    by_contra hne
    rw [Finset.mem_coe, mem_neighborFinset] at hf₁ hf₂
    exact hdist2 f₁ f₂ hne (Or.inr ⟨e, hf₁.symm, hf₂⟩) hEq
  rw [Finset.card_image_of_injOn hinj, card_neighborFinset_eq_degree]
  exact min_le_right r _

private lemma maxDegree_lineGraph_h2 {k : ℕ} (hk : 2 ≤ k) :
    (completeKaryTreeOfHeight k 2).lineGraph.maxDegree = 2 * k - 1 := by
  have hk1 : 1 ≤ k := by omega
  have hM : ∑ i ∈ Finset.range 2, k ^ i = 1 + k := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
  have hN := sum_range_pow_succ_eq k 2
  have h0N := one_le_sum_range_pow k 2
  have h1N := one_lt_sum_range_pow hk1 (by decide : 1 ≤ 2)
  refine le_antisymm ?_ ?_
  · refine SimpleGraph.maxDegree_le_of_forall_degree_le _ (2 * k - 1) fun e ↦ ?_
    let u := childVal e; have hu_pos := (childVal_pos_and_lt e).1
    have hu_lt := (childVal_pos_and_lt e).2; let p := (u - 1) / k
    have hp_lt := div_lt_of_lt_mul_add_one hu_pos (hN ▸ hu_lt)
    have hMN : ∑ i ∈ Finset.range 2, k ^ i < ∑ i ∈ Finset.range (2 + 1), k ^ i := by
      have := Nat.le_mul_of_pos_left (∑ i ∈ Finset.range 2, k ^ i) hk1; omega
    have hadj_pu : (completeKaryTreeOfHeight k 2).Adj ⟨p, hp_lt.trans hMN⟩ ⟨u, hu_lt⟩ :=
      completeKaryTreeOfHeight_adj.mpr ⟨by omega, Or.inl ⟨hu_pos, rfl⟩⟩
    have he_eq : e = ⟨s(⟨p, hp_lt.trans hMN⟩, ⟨u, hu_lt⟩), hadj_pu⟩ :=
      Subtype.ext (edge_eq_parent_childVal e)
    rw [he_eq, degree_lineGraph_eq hadj_pu]
    have h : p * k + 1 ≤ u ∧ u < p * k + 1 + k :=
      (pos_and_div_eq_iff (by omega)).mp ⟨hu_pos, rfl⟩
    by_cases hp0 : p = 0
    · have hp_eq : (⟨p, hp_lt.trans hMN⟩ : Fin (∑ i ∈ Finset.range (2 + 1), k ^ i)) =
          ⟨0, h0N⟩ := Fin.ext hp0
      rw [hp0, zero_mul] at h
      rw [hp_eq, degree_completeKaryTreeOfHeight_zero hk1 (by decide),
        degree_completeKaryTreeOfHeight_internal hk1 hu_pos (by dsimp only; omega)]
      omega
    · have hp_pos : 0 < p := Nat.pos_of_ne_zero hp0
      have hmul := Nat.mul_le_mul_right k hp_pos
      rw [degree_completeKaryTreeOfHeight_internal hk1 hp_pos hp_lt,
        degree_completeKaryTreeOfHeight_leaf hk1 (by decide) (by dsimp only; rw [hM]; omega)]
      omega
  · have hdeg := degree_lineGraph_eq (adj_zero_one (h := 2) hk1 (by decide))
    rw [degree_completeKaryTreeOfHeight_zero hk1 (by decide),
      degree_completeKaryTreeOfHeight_internal hk1 (u := ⟨1, h1N⟩)
        (by simp) (by dsimp only; rw [hM]; omega)] at hdeg
    have hle := SimpleGraph.degree_le_maxDegree (completeKaryTreeOfHeight k 2).lineGraph
      ⟨s(⟨0, h0N⟩, ⟨1, h1N⟩), adj_zero_one hk1 (by decide)⟩
    omega

private lemma maxDegree_lineGraph_h3 {k h : ℕ} (hk : 2 ≤ k) (hh : 3 ≤ h) :
    (completeKaryTreeOfHeight k h).lineGraph.maxDegree = 2 * k := by
  have hk1 : 1 ≤ k := by omega
  have hM : 1 + k + k ^ 2 ≤ ∑ i ∈ Finset.range h, k ^ i := one_add_add_sq_le_sum_range_pow hh
  have hk2 : 4 ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul hk hk
  have hk1M : k + 1 < ∑ i ∈ Finset.range h, k ^ i := by omega
  have hN := sum_range_pow_succ_eq k h
  have hMN : ∑ i ∈ Finset.range h, k ^ i ≤ ∑ i ∈ Finset.range (h + 1), k ^ i := by
    have := Nat.le_mul_of_pos_left (∑ i ∈ Finset.range h, k ^ i) hk1; omega
  have h1M : 1 < ∑ i ∈ Finset.range h, k ^ i := by omega
  have h1N := h1M.trans_le hMN; have hk1N := hk1M.trans_le hMN
  have hadj : (completeKaryTreeOfHeight k h).Adj ⟨1, h1N⟩ ⟨k + 1, hk1N⟩ :=
    completeKaryTreeOfHeight_adj.mpr ⟨by omega, Or.inl ⟨by simp, by
      simp [Nat.div_self (by omega : 0 < k)]⟩⟩
  refine le_antisymm ?_ ?_
  · refine SimpleGraph.maxDegree_le_of_forall_degree_le _ (2 * k) fun e ↦ ?_
    rcases e with ⟨⟨a, b⟩, hab⟩
    change (completeKaryTreeOfHeight k h).Adj a b at hab
    rw [degree_lineGraph_eq hab]
    have ha := degree_completeKaryTreeOfHeight_le hk1 (by omega : 1 ≤ h) a
    have hb := degree_completeKaryTreeOfHeight_le hk1 (by omega : 1 ≤ h) b
    omega
  · have hdeg := degree_lineGraph_eq hadj
    rw [degree_completeKaryTreeOfHeight_internal hk1 (u := ⟨1, h1N⟩) (by simp) h1M,
      degree_completeKaryTreeOfHeight_internal hk1 (u := ⟨k + 1, hk1N⟩) (by simp) hk1M] at hdeg
    have hle := SimpleGraph.degree_le_maxDegree (completeKaryTreeOfHeight k h).lineGraph
      ⟨s(⟨1, h1N⟩, ⟨k + 1, hk1N⟩), hadj⟩
    omega

/-- For `2 ≤ k`, the line graph of `completeKaryTreeOfHeight k 2` has maximum degree `2k - 1`
and `(2k - 1)`-th order conditional chromatic number `2k`. -/
theorem thm5_h2_maxDegree {k : ℕ} (hk : 2 ≤ k) :
    (completeKaryTreeOfHeight k 2).lineGraph.maxDegree = 2 * k - 1 ∧
      condChromaticNumber (completeKaryTreeOfHeight k 2).lineGraph (2 * k - 1) = 2 * k := by
  have hmax := maxDegree_lineGraph_h2 hk
  refine ⟨hmax, ?_⟩
  have hk1 : 1 ≤ k := by omega
  have := nonempty_edgeSet_of_pos hk1 (by decide : 1 ≤ 2)
  have hM : ∑ i ∈ Finset.range 2, k ^ i = 1 + k := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
  have hN := sum_range_pow_succ_eq k 2
  rw [condChromaticNumber_eq_rDynamicChromaticNumber (by omega : 0 < 2 * k - 1)]
  refine le_antisymm ?_ ?_
  · rw [show (2 : ℕ∞) * k = ((2 * k : ℕ) : ℕ∞) by norm_cast, rDynamicChromaticNumber_le_iff]
    refine rDynamicColorable_of_greedyColor hk1 (by omega : 0 < 2 * k) (fun e ↦ ?_) (2 * k - 1)
    have hp_lt := div_lt_of_lt_mul_add_one (childVal_pos_and_lt e).1
      (hN ▸ (childVal_pos_and_lt e).2)
    have hpp : parentIdx k (parentIdx k (childVal e)) = 0 :=
      Nat.div_eq_of_lt (by dsimp only [parentIdx]; rw [hM] at hp_lt; omega)
    have hcard := card_forbIdx_le_ite hk1 (childVal_pos_and_lt e).1
    simp only [hpp, ↓reduceIte] at hcard; omega
  · have hlb := min_maxDegree_add_one_le_rDynamicChromaticNumber
      (completeKaryTreeOfHeight k 2).lineGraph (2 * k - 1)
    rw [hmax, min_self] at hlb
    simpa [show 2 * k - 1 + 1 = 2 * k by omega, Nat.cast_mul, Nat.cast_ofNat] using hlb

/-- At `k = 2` and `h = 2`, `(completeKaryTreeOfHeight 2 2).lineGraph` has maximum degree `3`
and `3`-rd order conditional chromatic number `4 ≠ 2 * 2 + 1`. -/
theorem thm5_h2_counterexample :
    (completeKaryTreeOfHeight 2 2).lineGraph.maxDegree = 3 ∧
      condChromaticNumber (completeKaryTreeOfHeight 2 2).lineGraph 3 = 4 ∧
      condChromaticNumber (completeKaryTreeOfHeight 2 2).lineGraph 3 ≠ 2 * 2 + 1 := by
  have h := thm5_h2_maxDegree (k := 2) le_rfl
  have h2 : condChromaticNumber (completeKaryTreeOfHeight 2 2).lineGraph 3 = 4 := by
    calc condChromaticNumber (completeKaryTreeOfHeight 2 2).lineGraph 3
        = (2 : ℕ∞) * (2 : ℕ) := h.2
      _ = ((4 : ℕ) : ℕ∞) := by norm_cast
      _ = 4 := by simp only [Nat.cast_ofNat]
  refine ⟨by simpa using h.1, h2, ?_⟩
  rw [h2]; exact_mod_cast (by decide : 4 ≠ 2 * 2 + 1)

/-- For `2 ≤ k` and `3 ≤ h`, the line graph of `completeKaryTreeOfHeight k h` has maximum degree
`2k` and `2k`-th order conditional chromatic number `2k + 1`. -/
theorem thm5_h3_maxDegree {k h : ℕ} (hk : 2 ≤ k) (hh : 3 ≤ h) :
    (completeKaryTreeOfHeight k h).lineGraph.maxDegree = 2 * k ∧
      condChromaticNumber (completeKaryTreeOfHeight k h).lineGraph (2 * k) = 2 * k + 1 := by
  have hmax := maxDegree_lineGraph_h3 hk hh
  refine ⟨hmax, ?_⟩
  have hk1 : 1 ≤ k := by omega
  have := nonempty_edgeSet_of_pos hk1 (by omega : 1 ≤ h)
  rw [condChromaticNumber_eq_rDynamicChromaticNumber (by omega : 0 < 2 * k)]
  refine le_antisymm ?_ ?_
  · rw [show (2 : ℕ∞) * k + 1 = ((2 * k + 1 : ℕ) : ℕ∞) by norm_cast,
      rDynamicChromaticNumber_le_iff]
    refine rDynamicColorable_of_greedyColor hk1 (by omega : 0 < 2 * k + 1) (fun e ↦ ?_) (2 * k)
    have hcard := card_forbIdx_le_ite hk1 (childVal_pos_and_lt e).1
    split_ifs at hcard <;> omega
  · have hlb := min_maxDegree_add_one_le_rDynamicChromaticNumber
      (completeKaryTreeOfHeight k h).lineGraph (2 * k)
    rw [hmax, min_self] at hlb
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using hlb

end MaxDegreeAndGreedy

end Papers.arxiv_1106_3456
