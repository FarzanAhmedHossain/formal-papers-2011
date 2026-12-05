module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Satyanarayana Reddy, Shashank K Mehta,
   "Pattern polynomial graphs", arXiv:1106.4745 (v1), https://arxiv.org/abs/1106.4745. Original
   paper copyright (c) 2011 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Papers.arxiv_1106_4745.CompactGraphs

import Mathlib.Analysis.Convex.DoublyStochasticMatrix
import Mathlib.Analysis.Convex.Hull
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Papers.arxiv_1106_4745.LineGraphWhitney

/-!
# Godsil's Non-Compactness Theorem for `L(K_n)` (`arXiv:1106.4745`, §4 Part 2)

Formalizes Godsil's theorem (`main.tex:637`) that `(⊤ : SimpleGraph (Fin n)).lineGraph` is not
compact for `n ≥ 7`, using the equitable `C_3 ⊔ C_{n-3}` block-averaging doubly stochastic
matrix `Q` and Whitney's clique-star rigidity (`LineGraphWhitney.lean`), under standard Lean axioms.

## Source correspondence & errata

* `main.tex` line 637. Errata: None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_1106_4745

section LineGraphComplete

/-- **Godsil's Non-Compactness Theorem (`main.tex:637`)**: for every `n ≥ 7`, the line graph
`(⊤ : SimpleGraph (Fin n)).lineGraph` is not compact. -/
theorem not_isCompactGraph_lineGraph_top (n : ℕ) (hn : 7 ≤ n)
    [DecidableRel (⊤ : SimpleGraph (Fin n)).lineGraph.Adj] :
    ¬ IsCompactGraph (⊤ : SimpleGraph (Fin n)).lineGraph := by
  classical
  let K : SimpleGraph (Fin n) := ⊤
  let L := K.lineGraph
  let E := K.edgeSet
  let H := godsilSubgraph n hn
  let HE : Finset E := Finset.univ.filter fun e : E ↦ e.val ∈ H.edgeSet
  have hHE_card : HE.card = n := by
    have himg : HE.image Subtype.val = H.edgeFinset := by
      ext s; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        SimpleGraph.mem_edgeFinset, HE]
      refine ⟨fun ⟨e, he, hes⟩ ↦ hes ▸ he, fun hs ↦ ?_⟩
      have hsK : s ∈ K.edgeSet := SimpleGraph.edgeSet_mono (le_top : H ≤ K) hs
      exact ⟨⟨s, hsK⟩, hs, rfl⟩
    have h2 : 2 * HE.card = 2 * n := by
      rw [← Finset.card_image_of_injective HE Subtype.val_injective, himg,
        ← SimpleGraph.sum_degrees_eq_twice_card_edges]
      have hdeg : ∀ v : Fin n, H.degree v = 2 := fun v ↦ by convert godsilSubgraph_degree hn v
      simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      rw [Nat.mul_comm]
    omega
  have hE_card : Fintype.card E = n.choose 2 := by
    rw [SimpleGraph.card_edgeSet, SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
      Fintype.card_fin]
  have h2N : 2 * Fintype.card E = n * (n - 1) := by
    rw [hE_card, Nat.choose_two_right, Nat.mul_div_cancel']
    rcases Nat.even_mul_pred_self n with ⟨k, hk⟩
    exact ⟨k, by linarith⟩
  have hN_gt : n < Fintype.card E := by
    have h6n : 6 * n ≤ (n - 1) * n := Nat.mul_le_mul_right n (by omega)
    rw [Nat.mul_comm n (n - 1)] at h2N
    omega
  have hHEc_card : HEᶜ.card = Fintype.card E - n := by
    rw [Finset.card_compl, hHE_card]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hNn_pos : (0 : ℝ) < ((Fintype.card E - n : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt hN_gt
  let Q : Matrix E E ℝ := Matrix.of fun e₁ e₂ ↦
    if e₁ ∈ HE then (if e₂ ∈ HE then (n : ℝ)⁻¹ else 0)
    else (if e₂ ∈ HE then 0 else ((Fintype.card E - n : ℕ) : ℝ)⁻¹)
  have hQ_sym : ∀ e₁ e₂ : E, Q e₁ e₂ = Q e₂ e₁ := fun e₁ e₂ ↦ by
    dsimp [Q]; by_cases h1 : e₁ ∈ HE <;> by_cases h2 : e₂ ∈ HE <;> simp [h1, h2]
  have hQ_row : ∀ e₁ : E, ∑ e₂ : E, Q e₁ e₂ = 1 := fun e₁ ↦ by
    by_cases h1 : e₁ ∈ HE
    · simp only [Q, Matrix.of_apply, h1, ↓reduceIte, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const, hHE_card, nsmul_eq_mul]
      exact mul_inv_cancel₀ hn_pos.ne'
    · have hsum : ∑ e₂ : E, (if e₂ ∈ HE then (0 : ℝ) else ((Fintype.card E - n : ℕ) : ℝ)⁻¹) =
          ∑ _ ∈ HEᶜ, ((Fintype.card E - n : ℕ) : ℝ)⁻¹ := by
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
        refine Finset.sum_congr (by ext x; simp) fun _ _ ↦ rfl
      simp only [Q, Matrix.of_apply, h1, ↓reduceIte, hsum, Finset.sum_const, hHEc_card,
        nsmul_eq_mul]
      exact mul_inv_cancel₀ hNn_pos.ne'
  have hQ_ds : Q ∈ doublyStochastic ℝ E := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun e₁ e₂ ↦ ?_, hQ_row, fun e₂ ↦ ?_⟩
    · dsimp [Q]; split_ifs <;> positivity
    · simp_rw [hQ_sym _ e₂]; exact hQ_row e₂
  have hL_deg_and_HE : ∀ e : E,
      (L.neighborFinset e).card = 2 * n - 4 ∧
      (L.neighborFinset e ∩ HE).card = if e ∈ HE then 2 else 4 := fun e ↦ by
    obtain ⟨u, v, huv, he⟩ : ∃ u v : Fin n, u ≠ v ∧ e.val = s(u, v) := by
      rcases e with ⟨⟨a, b⟩, hab⟩
      exact ⟨a, b, fun h ↦ K.not_isDiag_of_mem_edgeSet hab (by rw [h]; rfl), rfl⟩
    obtain ⟨N, hFN, f, hf_card, _⟩ := lineGraph_top_neighbor_equiv e u v huv he
    have hdeg : (L.neighborFinset e).card = 2 * n - 4 := by
      rw [← hf_card, Fintype.card_congr f, Fintype.card_coe]
    refine ⟨hdeg, ?_⟩
    have hbij : (L.neighborFinset e ∩ HE).card =
        (H.neighborFinset u \ {v}).card + (H.neighborFinset v \ {u}).card := by
      let W := ↥(H.neighborFinset u \ {v}) ⊕ ↥(H.neighborFinset v \ {u})
      have hW_card : Fintype.card W =
          (H.neighborFinset u \ {v}).card + (H.neighborFinset v \ {u}).card := by
        rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
      rw [← hW_card, ← Fintype.card_coe]
      symm
      refine Fintype.card_congr ?_
      refine Equiv.ofBijective (fun w : W ↦ match w with
        | Sum.inl ⟨x, hx⟩ =>
          have hx' := Finset.mem_sdiff.mp hx
          have hadj : H.Adj u x := (SimpleGraph.mem_neighborFinset H u x).mp hx'.1
          have hxu : x ≠ u := (H.ne_of_adj hadj).symm
          have hxv : x ≠ v := Finset.notMem_singleton.mp hx'.2
          let ex : E := ⟨s(u, x), by
            rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]; exact hxu.symm⟩
          ⟨ex, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset L e ex).mpr
            ⟨fun eq ↦ by
              have hseq := (Subtype.ext_iff.mp eq).symm.trans he
              rw [Sym2.eq_iff] at hseq
              rcases hseq with ⟨_, hxv'⟩ | ⟨_, hxu'⟩
              · exact hxv hxv'
              · exact hxu hxu', u, by simp [he], by simp [ex]⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩⟩⟩
        | Sum.inr ⟨x, hx⟩ =>
          have hx' := Finset.mem_sdiff.mp hx
          have hadj : H.Adj v x := (SimpleGraph.mem_neighborFinset H v x).mp hx'.1
          have hxv : x ≠ v := (H.ne_of_adj hadj).symm
          have hxu : x ≠ u := Finset.notMem_singleton.mp hx'.2
          let ex : E := ⟨s(v, x), by
            rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]; exact hxv.symm⟩
          ⟨ex, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset L e ex).mpr
            ⟨fun eq ↦ by
              have hseq := (Subtype.ext_iff.mp eq).symm.trans he
              rw [Sym2.eq_iff] at hseq
              rcases hseq with ⟨hvu, _⟩ | ⟨_, hxv'⟩
              · exact huv hvu.symm
              · exact hxu hxv', v, by simp [he], by simp [ex]⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩⟩⟩) ⟨?_, ?_⟩
      · rintro (⟨x₁, hx₁⟩ | ⟨x₁, hx₁⟩) (⟨x₂, hx₂⟩ | ⟨x₂, hx₂⟩) h
        · have hval := congrArg (fun z : ↥(L.neighborFinset e ∩ HE) ↦ z.1.val) h
          dsimp at hval; rw [Sym2.eq_iff] at hval
          have h1u : u ≠ x₁ := H.ne_of_adj
            ((SimpleGraph.mem_neighborFinset H u x₁).mp (Finset.mem_sdiff.mp hx₁).1)
          rcases hval with ⟨_, rfl⟩ | ⟨_, hxu⟩
          · rfl
          · exact absurd hxu.symm h1u
        · have hval := congrArg (fun z : ↥(L.neighborFinset e ∩ HE) ↦ z.1.val) h
          dsimp at hval; rw [Sym2.eq_iff] at hval
          have hx2u : x₂ ≠ u := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hx₂).2
          rcases hval with ⟨huv', _⟩ | ⟨hux, _⟩
          · exact absurd huv' huv
          · exact absurd hux.symm hx2u
        · have hval := congrArg (fun z : ↥(L.neighborFinset e ∩ HE) ↦ z.1.val) h
          dsimp at hval; rw [Sym2.eq_iff] at hval
          have hx1u : x₁ ≠ u := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hx₁).2
          rcases hval with ⟨hvu, _⟩ | ⟨_, hxu⟩
          · exact absurd hvu.symm huv
          · exact absurd hxu hx1u
        · have hval := congrArg (fun z : ↥(L.neighborFinset e ∩ HE) ↦ z.1.val) h
          dsimp at hval; rw [Sym2.eq_iff] at hval
          have h1v : v ≠ x₁ := H.ne_of_adj
            ((SimpleGraph.mem_neighborFinset H v x₁).mp (Finset.mem_sdiff.mp hx₁).1)
          rcases hval with ⟨_, rfl⟩ | ⟨_, hxv⟩
          · rfl
          · exact absurd hxv.symm h1v
      · rintro ⟨e', he'⟩
        obtain ⟨he'L, he'HE⟩ := Finset.mem_inter.mp he'
        rw [SimpleGraph.mem_neighborFinset] at he'L
        obtain ⟨y, hy1, hy2⟩ := he'L.2
        rw [he] at hy1
        change y ∈ s(u, v) at hy1
        rw [Sym2.mem_iff] at hy1
        obtain ⟨x, hx⟩ := Sym2.mem_iff_exists.mp hy2
        have he'H : H.Adj y x := by
          have hm := (Finset.mem_filter.mp he'HE).2
          rwa [hx, SimpleGraph.mem_edgeSet] at hm
        rcases hy1 with rfl | rfl
        · have hxv : x ≠ v := fun eq ↦
            he'L.1 (Subtype.ext (he.trans ((by rw [eq] : s(y, v) = s(y, x)).trans hx.symm)))
          exact ⟨Sum.inl ⟨x, Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset H y x).mpr he'H,
            Finset.notMem_singleton.mpr hxv⟩⟩, Subtype.ext (Subtype.ext hx.symm)⟩
        · have hxu : x ≠ u := fun eq ↦
            he'L.1 (Subtype.ext (he.trans
              ((Sym2.eq_swap.trans (by rw [eq] : s(y, u) = s(y, x))).trans hx.symm)))
          exact ⟨Sum.inr ⟨x, Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset H y x).mpr he'H,
            Finset.notMem_singleton.mpr hxu⟩⟩, Subtype.ext (Subtype.ext hx.symm)⟩
    rw [hbij]
    have hdu : (H.neighborFinset u).card = 2 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact godsilSubgraph_degree hn u
    have hdv : (H.neighborFinset v).card = 2 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact godsilSubgraph_degree hn v
    by_cases heH : e ∈ HE
    · simp only [heH, ↓reduceIte]
      have hadj : H.Adj u v := by
        have hm := (Finset.mem_filter.mp heH).2; rwa [he, SimpleGraph.mem_edgeSet] at hm
      have hv_mem : v ∈ H.neighborFinset u := (SimpleGraph.mem_neighborFinset H u v).mpr hadj
      have hu_mem : u ∈ H.neighborFinset v := (SimpleGraph.mem_neighborFinset H v u).mpr hadj.symm
      rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hv_mem,
        Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hu_mem]
      omega
    · simp only [heH, ↓reduceIte]
      have hnadj : ¬ H.Adj u v := fun hadj ↦ heH (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [he, SimpleGraph.mem_edgeSet]; exact hadj⟩)
      have hv_nmem : v ∉ H.neighborFinset u := fun hm ↦
        hnadj ((SimpleGraph.mem_neighborFinset H u v).mp hm)
      have hu_nmem : u ∉ H.neighborFinset v := fun hm ↦
        hnadj ((SimpleGraph.mem_neighborFinset H v u).mp hm).symm
      rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hv_nmem,
        Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hu_nmem, hdu, hdv]
  have hQ_comm : Q * L.adjMatrix ℝ = L.adjMatrix ℝ * Q := by
    have hratio : (4 : ℝ) / (n : ℝ) = (2 * ((n : ℝ) - 3)) / ((Fintype.card E - n : ℕ) : ℝ) := by
      have hsub : ((Fintype.card E - n : ℕ) : ℝ) = (Fintype.card E : ℝ) - (n : ℝ) := by
        exact_mod_cast (Nat.cast_sub hN_gt.le : ((Fintype.card E - n : ℕ) : ℝ) = _)
      have h2Nr : (2 : ℝ) * (Fintype.card E : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
        have h1 : (2 * Fintype.card E : ℕ) = n * (n - 1) := h2N
        have := congrArg (Nat.cast : ℕ → ℝ) h1
        push_cast [show 1 ≤ n by omega] at this
        exact this
      have hsub_ne : (Fintype.card E : ℝ) - (n : ℝ) ≠ 0 := by
        rw [← hsub]; exact hNn_pos.ne'
      rw [hsub, div_eq_div_iff hn_pos.ne' hsub_ne]
      linear_combination 2 * h2Nr
    have hQA_eval : ∀ e₁ e₂ : E, (Q * L.adjMatrix ℝ) e₁ e₂ =
        if e₁ ∈ HE then
          (if e₂ ∈ HE then 2 * (n : ℝ)⁻¹ else 4 * (n : ℝ)⁻¹)
        else
          (if e₂ ∈ HE then (2 * ((n : ℝ) - 3)) * ((Fintype.card E - n : ℕ) : ℝ)⁻¹
            else (2 * ((n : ℝ) - 4)) * ((Fintype.card E - n : ℕ) : ℝ)⁻¹) := fun e₁ e₂ ↦ by
      rw [SimpleGraph.mul_adjMatrix_apply]
      obtain ⟨hdeg2, hHE2⟩ := hL_deg_and_HE e₂
      have hHEc2 : (L.neighborFinset e₂ ∩ HEᶜ).card = (L.neighborFinset e₂).card -
          (L.neighborFinset e₂ ∩ HE).card := by
        have hpart := Finset.card_sdiff_add_card_inter (L.neighborFinset e₂) HE
        have hsdiff : L.neighborFinset e₂ \ HE = L.neighborFinset e₂ ∩ HEᶜ := by ext x; simp
        rw [hsdiff] at hpart
        omega
      by_cases h1 : e₁ ∈ HE
      · simp only [Q, Matrix.of_apply, h1, ↓reduceIte]
        have hsplit : ∑ e ∈ L.neighborFinset e₂,
            (if e ∈ HE then (n : ℝ)⁻¹ else 0) =
            ((L.neighborFinset e₂ ∩ HE).card : ℝ) * (n : ℝ)⁻¹ := by
          rw [← Finset.sum_filter]
          simp [Finset.filter_mem_eq_inter]
        rw [hsplit, hHE2]
        by_cases h2 : e₂ ∈ HE <;> simp [h2]
      · simp only [Q, Matrix.of_apply, h1, ↓reduceIte]
        have hsplit : ∑ e ∈ L.neighborFinset e₂,
            (if e ∈ HE then (0 : ℝ) else ((Fintype.card E - n : ℕ) : ℝ)⁻¹) =
            ((L.neighborFinset e₂ ∩ HEᶜ).card : ℝ) * ((Fintype.card E - n : ℕ) : ℝ)⁻¹ := by
          have hnot_eq : (L.neighborFinset e₂).filter (fun e ↦ ¬ e ∈ HE) =
              L.neighborFinset e₂ ∩ HEᶜ := by ext x; simp
          rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, hnot_eq, Finset.sum_const,
            nsmul_eq_mul]
        rw [hsplit, hHEc2, hdeg2, hHE2]
        by_cases h2 : e₂ ∈ HE <;> simp only [h2, ↓reduceIte] <;> congr 1
        · have hsub1 : (2 * n - 4 - 2 : ℕ) = 2 * (n - 3) := by omega
          rw [hsub1]; push_cast [show 3 ≤ n by omega]; ring
        · have hsub2 : (2 * n - 4 - 4 : ℕ) = 2 * (n - 4) := by omega
          rw [hsub2]; push_cast [show 4 ≤ n by omega]; ring
    ext e₁ e₂
    have hAQ : (L.adjMatrix ℝ * Q) e₁ e₂ = (Q * L.adjMatrix ℝ) e₂ e₁ := by
      have hs : (L.adjMatrix ℝ * Q)ᵀ = Q * L.adjMatrix ℝ := by
        rw [Matrix.transpose_mul, L.transpose_adjMatrix]
        congr 1; ext a b; exact hQ_sym b a
      rw [← hs, Matrix.transpose_apply]
    rw [hAQ, hQA_eval e₁ e₂, hQA_eval e₂ e₁]
    by_cases h1 : e₁ ∈ HE <;> by_cases h2 : e₂ ∈ HE <;> simp only [h1, h2, ↓reduceIte]
    · simpa [div_eq_mul_inv] using hratio
    · simpa [div_eq_mul_inv] using hratio.symm
  intro hcomp
  have hQ_hull := (isCompactGraph_iff.mp hcomp) Q hQ_ds hQ_comm
  rw [mem_convexHull_iff_exists_fintype] at hQ_hull
  obtain ⟨ι, hFι, w, f, hw_nn, hw_sum, hf_mem, hf_eq⟩ := hQ_hull
  let _ : NeZero n := ⟨by omega⟩
  have h0v : (0 : Fin n).val = 0 := rfl
  have h1v : (1 : Fin n).val = 1 := Nat.mod_eq_of_lt (by linarith)
  have h2v : (2 : Fin n).val = 2 := Nat.mod_eq_of_lt (by linarith)
  have h3v : (3 : Fin n).val = 3 := Nat.mod_eq_of_lt (by linarith)
  have h4v : (4 : Fin n).val = 4 := Nat.mod_eq_of_lt (by linarith)
  let e₀₁ : E := ⟨s((0 : Fin n), (1 : Fin n)), by
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
    exact Fin.ne_of_val_ne (by rw [h0v, h1v]; omega)⟩
  let e₃₄ : E := ⟨s((3 : Fin n), (4 : Fin n)), by
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
    exact Fin.ne_of_val_ne (by rw [h3v, h4v]; omega)⟩
  have he₀₁_HE : e₀₁ ∈ HE := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [SimpleGraph.mem_edgeSet, godsilSubgraph_adj]
    left; exact ⟨by rw [h0v]; decide, by rw [h1v]; decide,
      Fin.ne_of_val_ne (by rw [h0v, h1v]; decide)⟩
  have he₃₄_HE : e₃₄ ∈ HE := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [SimpleGraph.mem_edgeSet, godsilSubgraph_adj]
    have h1_lt_m : 1 < n - 3 := by omega
    right; refine ⟨le_of_eq h3v.symm, by rw [h4v]; decide, Or.inl ?_⟩
    rw [h3v, h4v, Nat.sub_self, zero_add, Nat.mod_eq_of_lt h1_lt_m]
  have hQ_pos : 0 < Q e₃₄ e₀₁ := by
    simp [Q, he₀₁_HE, he₃₄_HE, hn_pos]
  have hex_i : ∃ i : ι, 0 < w i ∧ f i e₃₄ e₀₁ ≠ 0 := by
    by_contra! hall
    have h0 : Q e₃₄ e₀₁ = 0 := by
      rw [← hf_eq, Matrix.sum_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rcases eq_or_lt_of_le (hw_nn i) with hw0 | hwpos
      · simp [← hw0]
      · simp [hall i hwpos]
    linarith
  obtain ⟨i₀, hwi₀_pos, hfi₀_ne⟩ := hex_i
  obtain ⟨φ, hφ_eq⟩ := hf_mem i₀
  have hφ_e₀₁ : φ e₀₁ = e₃₄ := by
    have h1 : autPermMatrixReal φ.toEquiv e₃₄ e₀₁ ≠ 0 := by rwa [hφ_eq]
    simpa [autPermMatrixReal_apply] using h1
  have hQ_pres : ∀ e : E, e ∈ HE → φ e ∈ HE := fun e he ↦ by
    have hQ_ge : w i₀ ≤ Q (φ e) e := by
      have hterm : w i₀ = (w i₀ • f i₀) (φ e) e := by
        rw [← hφ_eq]; simp [autPermMatrixReal_apply]
      have hle : (w i₀ • f i₀) (φ e) e ≤ ∑ j : ι, (w j • f j) (φ e) e := by
        refine Finset.single_le_sum (f := fun j ↦ (w j • f j) (φ e) e)
          (fun j _ ↦ ?_) (Finset.mem_univ i₀)
        obtain ⟨ψ, hψ⟩ := hf_mem j
        rw [← hψ, Matrix.smul_apply, smul_eq_mul, autPermMatrixReal_apply]
        split_ifs
        · exact mul_nonneg (hw_nn j) zero_le_one
        · simp
      rw [← hterm] at hle
      rwa [← hf_eq, Matrix.sum_apply]
    have hQ_gt : 0 < Q (φ e) e := hwi₀_pos.trans_le hQ_ge
    by_contra hnot
    simp [Q, he, hnot] at hQ_gt
  let S_star (v : Fin n) : Finset E := Finset.univ.filter fun e : E ↦ v ∈ e.val
  have hS_card : ∀ v : Fin n, (S_star v).card = n - 1 := fun v ↦ by
    have hmemE : ∀ {w : Fin n}, w ≠ v → s(v, w) ∈ E := fun {w} hw ↦ by
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]; exact hw.symm
    have hcard : (Finset.univ.erase v).card = (S_star v).card := by
      refine Finset.card_bij
        (fun w hw ↦ (⟨s(v, w), hmemE (Finset.mem_erase.mp hw).1⟩ : E)) ?_ ?_ ?_
      · intro w hw; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
      · intro w₁ _ w₂ hw₂ h
        have hv1 := congrArg Subtype.val h
        rw [Sym2.eq_iff] at hv1
        rcases hv1 with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2
        · exact absurd h1.symm (Finset.mem_erase.mp hw₂).1
      · intro e he
        obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp (Finset.mem_filter.mp he).2
        have hwv : w ≠ v := fun eq ↦
          K.not_isDiag_of_mem_edgeSet e.2 (by rw [hw, eq]; rfl)
        exact ⟨w, Finset.mem_erase.mpr ⟨hwv, Finset.mem_univ w⟩, Subtype.ext hw.symm⟩
    rw [← hcard, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
      Fintype.card_fin]
  have hS_clique : ∀ v : Fin n, ∀ a ∈ S_star v, ∀ b ∈ S_star v, a ≠ b → L.Adj a b :=
    fun v a ha b hb hab ↦
      ⟨hab, v, (Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩
  have hσ_ex : ∀ v : Fin n, ∃! w : Fin n, (S_star v).map φ.toEquiv.toEmbedding = S_star w := by
    intro v
    let C := (S_star v).map φ.toEquiv.toEmbedding
    have hC_card : 4 ≤ C.card := by rw [Finset.card_map, hS_card v]; omega
    have hC_clique : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → L.Adj a b := fun a ha b hb hab ↦ by
      obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_map.mp hb
      exact φ.map_rel_iff.mpr (hS_clique v a₀ ha₀ b₀ hb₀ (fun eq ↦ hab (congrArg φ eq)))
    obtain ⟨w, hw, hw_uniq⟩ := whitney_clique_star C hC_card hC_clique
    have hsub : C ⊆ S_star w := fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw e he⟩
    have heq : C = S_star w := Finset.eq_of_subset_of_card_le hsub
      (by rw [Finset.card_map, hS_card v, hS_card w])
    refine ⟨w, heq, fun w' hw' ↦ hw_uniq w' fun e he ↦ ?_⟩
    dsimp [C] at he; rw [hw'] at he; exact (Finset.mem_filter.mp he).2
  let σfun (v : Fin n) : Fin n := (hσ_ex v).choose
  have hσ_spec : ∀ v : Fin n, (S_star v).map φ.toEquiv.toEmbedding = S_star (σfun v) :=
    fun v ↦ (hσ_ex v).choose_spec.1
  have hσ_inj : Function.Injective σfun := fun v₁ v₂ heq ↦ by
    have hS : S_star v₁ = S_star v₂ :=
      Finset.map_injective φ.toEquiv.toEmbedding ((hσ_spec v₁).trans (heq ▸ (hσ_spec v₂).symm))
    by_contra hne
    obtain ⟨x, hx1, hx2⟩ : ∃ x : Fin n, x ≠ v₁ ∧ x ≠ v₂ := by
      have hlt : ({v₁, v₂} : Finset (Fin n)).card < Fintype.card (Fin n) := by
        calc ({v₁, v₂} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
          _ < n := by omega
          _ = Fintype.card (Fin n) := (Fintype.card_fin n).symm
      obtain ⟨x, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      exact ⟨x, hx.2.1, hx.2.2⟩
    let ex : E := ⟨s(v₁, x), by
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]; exact hx1.symm⟩
    have hex1 : ex ∈ S_star v₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ex]⟩
    have hex2 : ex ∈ S_star v₂ := hS ▸ hex1
    have hv2 := (Finset.mem_filter.mp hex2).2
    simp only [ex, Sym2.mem_iff] at hv2
    rcases hv2 with h | h
    · exact hne h.symm
    · exact absurd h.symm hx2
  have hφ_edge : ∀ u v : Fin n, ∀ huv : K.Adj u v,
      (φ ⟨s(u, v), huv⟩).val = s(σfun u, σfun v) := fun u v huv ↦ by
    let e : E := ⟨s(u, v), huv⟩
    have heu : φ e ∈ S_star (σfun u) := by
      rw [← hσ_spec u, Finset.mem_map]
      exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [e]⟩, rfl⟩
    have hev : φ e ∈ S_star (σfun v) := by
      rw [← hσ_spec v, Finset.mem_map]
      exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [e]⟩, rfl⟩
    have hu_mem : σfun u ∈ (φ e).val := (Finset.mem_filter.mp heu).2
    have hv_mem : σfun v ∈ (φ e).val := (Finset.mem_filter.mp hev).2
    obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.mp hu_mem
    have hzv : σfun v = σfun u ∨ σfun v = z := by simpa [hz, Sym2.mem_iff] using hv_mem
    rcases hzv with h | rfl
    · exact absurd (hσ_inj h.symm) (K.ne_of_adj huv)
    · exact hz
  let e₁₂ : E := ⟨s((1 : Fin n), (2 : Fin n)), by
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
    exact Fin.ne_of_val_ne (by rw [h1v, h2v]; omega)⟩
  let e₀₂ : E := ⟨s((0 : Fin n), (2 : Fin n)), by
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
    exact Fin.ne_of_val_ne (by rw [h0v, h2v]; omega)⟩
  have he₁₂_HE : e₁₂ ∈ HE := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [SimpleGraph.mem_edgeSet, godsilSubgraph_adj]
    left; exact ⟨by rw [h1v]; omega, by rw [h2v]; omega,
      Fin.ne_of_val_ne (by rw [h1v, h2v]; omega)⟩
  have he₀₂_HE : e₀₂ ∈ HE := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [SimpleGraph.mem_edgeSet, godsilSubgraph_adj]
    left; exact ⟨by rw [h0v]; omega, by rw [h2v]; omega,
      Fin.ne_of_val_ne (by rw [h0v, h2v]; omega)⟩
  have h01H : H.Adj (σfun 0) (σfun 1) := by
    have hmem := (Finset.mem_filter.mp (hQ_pres e₀₁ he₀₁_HE)).2
    rwa [hφ_edge 0 1 e₀₁.2, SimpleGraph.mem_edgeSet] at hmem
  have h12H : H.Adj (σfun 1) (σfun 2) := by
    have hmem := (Finset.mem_filter.mp (hQ_pres e₁₂ he₁₂_HE)).2
    rwa [hφ_edge 1 2 e₁₂.2, SimpleGraph.mem_edgeSet] at hmem
  have h02H : H.Adj (σfun 0) (σfun 2) := by
    have hmem := (Finset.mem_filter.mp (hQ_pres e₀₂ he₀₂_HE)).2
    rwa [hφ_edge 0 2 e₀₂.2, SimpleGraph.mem_edgeSet] at hmem
  have hs01 : s(σfun 0, σfun 1) = s((3 : Fin n), (4 : Fin n)) := by
    have hv := congrArg Subtype.val hφ_e₀₁
    rwa [hφ_edge 0 1 e₀₁.2] at hv
  rw [Sym2.eq_iff] at hs01
  have hge0 : 3 ≤ (σfun 0).val := by
    rcases hs01 with ⟨h3, _⟩ | ⟨h4, _⟩
    · rw [h3, h3v]
    · rw [h4, h4v]; omega
  have hge1 : 3 ≤ (σfun 1).val := by
    rcases hs01 with ⟨_, h4⟩ | ⟨_, h3⟩
    · rw [h4, h4v]; omega
    · rw [h3, h3v]
  have hge2 : 3 ≤ (σfun 2).val := by
    rw [godsilSubgraph_adj] at h12H
    rcases h12H with ⟨h1lt, _⟩ | ⟨_, h2ge, _⟩
    · omega
    · exact h2ge
  exact triangle_free_tail_godsilSubgraph hn hge0 hge1 hge2 h01H h12H h02H

end LineGraphComplete

end Papers.arxiv_1106_4745
