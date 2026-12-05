module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anant Jindal, Gazal Kochar, Manjish Pal,
   "Maximum Matchings via Glauber Dynamics", arXiv:1107.2482, https://arxiv.org/abs/1107.2482.
   Original paper copyright (c) 2011 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.MarkovChain.Coupling
public import CslibFrontier.Probability.MarkovChain.PathCoupling
public import Papers.arxiv_1107_2482.Defs
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Ergodicity, Path Coupling, and Stationary Gibbs Mass

This module proves the sound positive results from Sections 4 and 5 of Anant Jindal, Gazal Kochar,
and Manjish Pal, *Maximum Matchings via Glauber Dynamics* (`arXiv:1107.2482`):

* **Section 4, Lemma 1 (`main.tex:351-353`)**: The matching Glauber dynamics `glauberChain` is
  irreducible, aperiodic (hence ergodic), and reversible with respect to `gibbsPMF`, so `gibbsPMF`
  is its unique stationary distribution (`lemma_ergodic_stationary`).
* **Section 5.1, Theorem 2 (`\label{bd97}`, `main.tex:392-403`)**: Bubley–Dyer path coupling
  mixing-time bound (`theorem_bubley_dyer_path_coupling_ceil` for all `D ≥ 1` and the ceiling-free
  form `theorem_bubley_dyer_path_coupling` for `D ≥ 2`), derived from
  `Cslib.Probability.MarkovChain.IsStationary.mixingTime_le_of_pathCoupling`. Also verifies that
  the symmetric-difference metric `Φ(σ, η) = |σ ⊕ η|` is a path metric on `Matching G`
  (`isPathMetric_symmDiffCard`, `main.tex:495-498`).
* **Section 5, sound stationary/post-mixing part of Theorem 3 (`\label{prob}`,
  `main.tex:533-587`)**: For `λ ≥ 2 ^ |E|`, the Gibbs distribution assigns probability
  `> 1 / 2 > 10 / 21` to maximum matchings (`gibbs_probMaxMatching_gt_half`), so running
  `glauberChain` for at least `T_{mix}` steps lands on a maximum matching with probability at least
  `20 / 189` (`probMaxMatching_ge_of_mixingTime_le`). (The claim that `10 m log n` steps suffice
  is refuted in `Refutations.lean`.)
-/

public section

open scoped ENNReal Cslib.Probability.PMF
open Cslib.Probability Cslib.Probability.PMF SimpleGraph

namespace Papers.arxiv_1107_2482

/-! ### Transition Probabilities and Reversibility of `glauberChain` -/

section GlauberProperties

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Exact transition probability of `glauberChain` for inserting an edge `e ∉ σ.edges` when
insertion is allowed. -/
theorem glauberChain_apply_tryInsert_of_notMem {lam : ℝ} (hlam : 0 < lam)
    (hE : G.edgeFinset.Nonempty) {σ : Matching G} {e : Sym2 V}
    (he : e ∉ σ.edges) (hins : σ.CanInsert e) :
    ((glauberChain G lam hlam hE) σ (σ.tryInsert e)).toReal =
      lam / ((G.edgeFinset.card : ℝ) * (1 + lam)) := by
  classical
  have hden : 0 < 1 + lam := by linarith
  have heG : e ∈ G.edgeFinset := (G.mem_edgeFinset).mpr (Matching.canInsert_iff.mp hins).1
  rw [glauberChain_apply_toReal]
  have hterm : ∀ e' ∈ G.edgeFinset,
      ((glauberEdgeStep G lam hlam σ e') (σ.tryInsert e)).toReal =
        if e' = e then lam / (1 + lam) else 0 := by
    intro e' _
    rw [glauberEdgeStep_apply_toReal]
    have hne_erase : σ.tryInsert e ≠ σ.erase e' := by
      intro heq
      have hc1 := Matching.card_tryInsert_of_notMem he hins
      have hc2 := Matching.card_erase_le σ e'
      rw [heq] at hc1
      omega
    rw [ite_eq_right hne_erase, add_zero]
    by_cases h' : e' = e
    · subst h'
      simp
    · rw [ite_eq_right h']
      refine ite_eq_right fun heq => h' ?_
      have hmem : e ∈ (σ.tryInsert e').edges := by
        rw [← heq]
        exact (Matching.mem_tryInsert_edges_of_canInsert hins).mpr (Or.inl rfl)
      by_cases hins' : σ.CanInsert e'
      · rcases (Matching.mem_tryInsert_edges_of_canInsert hins').mp hmem with rfl | hmem'
        · rfl
        · exact absurd hmem' he
      · rw [Matching.tryInsert_of_not_canInsert hins'] at hmem
        exact absurd hmem he
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' G.edgeFinset e, ite_eq_left heG]
  field_simp

/-- Exact transition probability of `glauberChain` for erasing an edge `e ∈ σ.edges`. -/
theorem glauberChain_apply_erase_of_mem {lam : ℝ} (hlam : 0 < lam)
    (hE : G.edgeFinset.Nonempty) {σ : Matching G} {e : Sym2 V} (he : e ∈ σ.edges) :
    ((glauberChain G lam hlam hE) σ (σ.erase e)).toReal =
      1 / ((G.edgeFinset.card : ℝ) * (1 + lam)) := by
  classical
  have heG : e ∈ G.edgeFinset := (G.mem_edgeFinset).mpr (σ.mem_edgeSet he)
  rw [glauberChain_apply_toReal]
  have hterm : ∀ e' ∈ G.edgeFinset,
      ((glauberEdgeStep G lam hlam σ e') (σ.erase e)).toReal =
        if e' = e then 1 / (1 + lam) else 0 := by
    intro e' _
    rw [glauberEdgeStep_apply_toReal]
    have hne_ins : σ.erase e ≠ σ.tryInsert e' := by
      intro heq
      have hc1 := Matching.card_erase_of_mem he
      have hc2 := Matching.card_le_tryInsert σ e'
      rw [← heq] at hc2
      omega
    rw [ite_eq_right hne_ins, zero_add]
    by_cases h' : e' = e
    · subst h'
      simp
    · rw [ite_eq_right h']
      refine ite_eq_right fun heq => h' ?_
      have hnot : e ∉ (σ.erase e').edges := by
        rw [← heq]
        simp
      by_contra hne
      exact hnot (Matching.mem_erase_edges.mpr ⟨Ne.symm hne, he⟩)
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' G.edgeFinset e, ite_eq_left heG]
  field_simp

/-- Every state has strictly positive self-loop probability in `glauberChain` (`main.tex:355-356`).
-/
theorem glauberChain_self_pos {lam : ℝ} (hlam : 0 < lam) (hE : G.edgeFinset.Nonempty)
    (σ : Matching G) : 0 < (glauberChain G lam hlam hE) σ σ := by
  classical
  have hreal : 0 < ((glauberChain G lam hlam hE) σ σ).toReal := by
    rw [glauberChain_apply_toReal]
    have hm : 0 < (G.edgeFinset.card : ℝ) := Nat.cast_pos.mpr hE.card_pos
    refine mul_pos (inv_pos.mpr hm) (Finset.sum_pos (fun e _ => ?_) hE)
    rw [glauberEdgeStep_apply_toReal]
    have hden : 0 < 1 + lam := by linarith
    by_cases he : e ∈ σ.edges
    · have ht : σ = σ.tryInsert e := (Matching.tryInsert_of_mem he).symm
      rw [ite_eq_left ht]
      have h2 : 0 ≤ (if σ = σ.erase e then 1 / (1 + lam) else 0) := by split_ifs <;> positivity
      linarith [div_pos hlam hden]
    · have hr : σ = σ.erase e := (Matching.erase_of_notMem he).symm
      rw [ite_eq_left hr]
      have h1 : 0 ≤ (if σ = σ.tryInsert e then lam / (1 + lam) else 0) := by
        split_ifs <;> positivity
      linarith [div_pos zero_lt_one hden]
  exact ENNReal.toReal_pos_iff.mp hreal |>.1

omit [DecidableRel G.Adj] in
/-- Detailed balance for a single-edge Glauber update (`main.tex:360-369`). -/
private theorem glauberEdgeStep_detailed_balance {lam : ℝ} (hlam : 0 < lam)
    (e : Sym2 V) (σ τ : Matching G) :
    ((gibbsPMF G lam hlam) σ).toReal * ((glauberEdgeStep G lam hlam σ e) τ).toReal =
      ((gibbsPMF G lam hlam) τ).toReal * ((glauberEdgeStep G lam hlam τ e) σ).toReal := by
  classical
  by_cases hst : σ = τ
  · subst hst
    rfl
  rw [gibbsPMF_apply_toReal, gibbsPMF_apply_toReal,
    glauberEdgeStep_apply_toReal, glauberEdgeStep_apply_toReal]
  have hZ : (partitionFn G lam) ≠ 0 := (partitionFn_pos G hlam).ne'
  have hden : (1 + lam) ≠ 0 := by linarith
  by_cases h1 : τ = σ.tryInsert e
  · have he_not : e ∉ σ.edges := fun hmem => hst (h1.trans (Matching.tryInsert_of_mem hmem)).symm
    have hins : σ.CanInsert e := by
      by_contra hnot
      exact hst (h1.trans (Matching.tryInsert_of_not_canInsert hnot)).symm
    have hτ_card : τ.card = σ.card + 1 := h1 ▸ Matching.card_tryInsert_of_notMem he_not hins
    have he_mem : e ∈ τ.edges := h1 ▸ (Matching.mem_tryInsert_edges_of_canInsert hins).mpr
      (Or.inl rfl)
    have h2 : τ ≠ σ.erase e := fun heq => hst (heq.trans (Matching.erase_of_notMem he_not)).symm
    have h3 : σ ≠ τ.tryInsert e := fun heq => hst (heq.trans (Matching.tryInsert_of_mem he_mem))
    have h4 : σ = τ.erase e := (h1 ▸ Matching.erase_tryInsert_of_notMem he_not hins).symm
    rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4, hτ_card, pow_succ]
    ring
  · by_cases h2 : τ = σ.erase e
    · have he_mem : e ∈ σ.edges := by
        by_contra hnot
        exact hst (h2.trans (Matching.erase_of_notMem hnot)).symm
      have hτ_card : τ.card + 1 = σ.card := h2 ▸ Matching.card_erase_of_mem he_mem
      have he_not : e ∉ τ.edges := by
        rw [h2]
        simp
      have h3 : σ = τ.tryInsert e := (h2 ▸ Matching.tryInsert_erase_of_mem he_mem).symm
      have h4 : σ ≠ τ.erase e := fun heq => hst (heq.trans (Matching.erase_of_notMem he_not))
      rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h3, ite_eq_right h4, ← hτ_card, pow_succ]
      ring
    · have h3 : σ ≠ τ.tryInsert e := by
        intro heq
        have he_not : e ∉ τ.edges := fun hmem =>
          hst (heq.trans (Matching.tryInsert_of_mem hmem))
        have hins : τ.CanInsert e := by
          by_contra hnot
          exact hst (heq.trans (Matching.tryInsert_of_not_canInsert hnot))
        exact h2 (heq ▸ (Matching.erase_tryInsert_of_notMem he_not hins).symm)
      have h4 : σ ≠ τ.erase e := by
        intro heq
        have he_mem : e ∈ τ.edges := by
          by_contra hnot
          exact hst (heq.trans (Matching.erase_of_notMem hnot))
        exact h1 (heq ▸ (Matching.tryInsert_erase_of_mem he_mem).symm)
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]
      simp

/-- `glauberChain` is reversible with respect to `gibbsPMF` (`main.tex:360-369`). -/
theorem glauberChain_isReversible {lam : ℝ} (hlam : 0 < lam) (hE : G.edgeFinset.Nonempty) :
    (glauberChain G lam hlam hE).IsReversible (gibbsPMF G lam hlam) := by
  intro σ τ
  have hreal :
      ((gibbsPMF G lam hlam) σ).toReal * ((glauberChain G lam hlam hE) σ τ).toReal =
        ((gibbsPMF G lam hlam) τ).toReal * ((glauberChain G lam hlam hE) τ σ).toReal := by
    rw [glauberChain_apply_toReal, glauberChain_apply_toReal,
      mul_left_comm ((gibbsPMF G lam hlam) σ).toReal,
      mul_left_comm ((gibbsPMF G lam hlam) τ).toReal]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => glauberEdgeStep_detailed_balance G hlam e σ τ
  have hne1 : (gibbsPMF G lam hlam) σ * (glauberChain G lam hlam hE) σ τ ≠ ⊤ :=
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  have hne2 : (gibbsPMF G lam hlam) τ * (glauberChain G lam hlam hE) τ σ ≠ ⊤ :=
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  rw [← ENNReal.toReal_eq_toReal_iff' hne1 hne2, ENNReal.toReal_mul, ENNReal.toReal_mul]
  exact hreal

/-- `gibbsPMF` is stationary for `glauberChain`. -/
theorem glauberChain_isStationary {lam : ℝ} (hlam : 0 < lam) (hE : G.edgeFinset.Nonempty) :
    (glauberChain G lam hlam hE).IsStationary (gibbsPMF G lam hlam) :=
  (glauberChain_isReversible G hlam hE).isStationary

/-- `glauberChain` is aperiodic (`main.tex:355-356`). -/
theorem glauberChain_isAperiodic {lam : ℝ} (hlam : 0 < lam) (hE : G.edgeFinset.Nonempty) :
    IsAperiodic (glauberChain G lam hlam hE) := by
  rw [isAperiodic_iff]
  intro σ d hd
  have h1 : 0 < ((glauberChain G lam hlam hE) ^ 1) σ σ := by
    simpa using glauberChain_self_pos G hlam hE σ
  exact Nat.dvd_one.mp (hd 1 zero_lt_one h1)

private theorem pow_pos_of_step_pos {S : Type*} {P : MarkovChain S} {x y z : S} {s t : ℕ}
    (h1 : 0 < (P ^ s) x y) (h2 : 0 < (P ^ t) y z) : 0 < (P ^ (s + t)) x z := by
  rw [MarkovChain.pow_add_apply, PMF.bind_apply]
  exact lt_of_lt_of_le (ENNReal.mul_pos h1.ne' h2.ne')
    (le_tsum (f := fun a => (P ^ s) x a * (P ^ t) a z) y)

/-- Any matching can reach `empty G` in `σ.card` steps of `glauberChain` (`main.tex:357-359`). -/
private theorem glauberChain_reaches_empty {lam : ℝ} (hlam : 0 < lam)
    (hE : G.edgeFinset.Nonempty) (σ : Matching G) :
    0 < ((glauberChain G lam hlam hE) ^ σ.card) σ (Matching.empty G) := by
  induction hn : σ.card generalizing σ with
  | zero =>
    obtain rfl : σ = Matching.empty G := Matching.card_eq_zero_iff.mp hn
    simp
  | succ k ih =>
    have hne : σ.edges.Nonempty := Finset.card_pos.mp
      (by rw [Matching.card_eq_edges_card] at hn; omega)
    obtain ⟨e, he⟩ := hne
    have hstep_real : 0 < ((glauberChain G lam hlam hE) σ (σ.erase e)).toReal := by
      rw [glauberChain_apply_erase_of_mem G hlam hE he]
      have hm : 0 < (G.edgeFinset.card : ℝ) := Nat.cast_pos.mpr hE.card_pos
      positivity
    have hstep : 0 < ((glauberChain G lam hlam hE) ^ 1) σ (σ.erase e) := by
      simpa using (ENNReal.toReal_pos_iff.mp hstep_real).1
    have hcard : (σ.erase e).card = k := by
      have := Matching.card_erase_of_mem he
      omega
    have hrest : 0 < ((glauberChain G lam hlam hE) ^ k) (σ.erase e) (Matching.empty G) := by
      simpa [hcard] using ih (σ.erase e) hcard
    have hadd : 1 + k = k + 1 := Nat.add_comm 1 k
    rw [← hadd]
    exact pow_pos_of_step_pos hstep hrest

/-- `empty G` can reach any matching `η` in `η.card` steps of `glauberChain`
(`main.tex:357-359`). -/
private theorem glauberChain_empty_reaches {lam : ℝ} (hlam : 0 < lam)
    (hE : G.edgeFinset.Nonempty) (η : Matching G) :
    0 < ((glauberChain G lam hlam hE) ^ η.card) (Matching.empty G) η := by
  induction hn : η.card generalizing η with
  | zero =>
    obtain rfl : η = Matching.empty G := Matching.card_eq_zero_iff.mp hn
    simp
  | succ k ih =>
    have hne : η.edges.Nonempty := Finset.card_pos.mp
      (by rw [Matching.card_eq_edges_card] at hn; omega)
    obtain ⟨e, he⟩ := hne
    have hcard : (η.erase e).card = k := by
      have := Matching.card_erase_of_mem he
      omega
    have hprev : 0 < ((glauberChain G lam hlam hE) ^ k) (Matching.empty G) (η.erase e) := by
      simpa [hcard] using ih (η.erase e) hcard
    have he_not : e ∉ (η.erase e).edges := by simp
    have hins : (η.erase e).CanInsert e := Matching.canInsert_erase he
    have hstep_real' :
        0 < ((glauberChain G lam hlam hE) (η.erase e) ((η.erase e).tryInsert e)).toReal := by
      rw [glauberChain_apply_tryInsert_of_notMem G hlam hE he_not hins]
      have hm : 0 < (G.edgeFinset.card : ℝ) := Nat.cast_pos.mpr hE.card_pos
      positivity
    have hstep_real : 0 < ((glauberChain G lam hlam hE) (η.erase e) η).toReal := by
      rwa [Matching.tryInsert_erase_of_mem he] at hstep_real'
    have hstep : 0 < ((glauberChain G lam hlam hE) ^ 1) (η.erase e) η := by
      simpa using (ENNReal.toReal_pos_iff.mp hstep_real).1
    exact pow_pos_of_step_pos hprev hstep

/-- `glauberChain` is irreducible (`main.tex:356-359`). -/
theorem glauberChain_isIrreducible {lam : ℝ} (hlam : 0 < lam) (hE : G.edgeFinset.Nonempty) :
    IsIrreducible (glauberChain G lam hlam hE) := by
  rw [isIrreducible_iff]
  intro σ η
  exact ⟨σ.card + η.card,
    pow_pos_of_step_pos (glauberChain_reaches_empty G hlam hE σ)
      (glauberChain_empty_reaches G hlam hE η)⟩

/-- `glauberChain` is ergodic (irreducible and aperiodic). -/
theorem glauberChain_isErgodic {lam : ℝ} (hlam : 0 < lam) (hE : G.edgeFinset.Nonempty) :
    IsErgodic (glauberChain G lam hlam hE) :=
  isErgodic_iff.mpr ⟨glauberChain_isIrreducible G hlam hE, glauberChain_isAperiodic G hlam hE⟩

/-- For any finite irreducible reversible Markov chain with strictly positive stationary
distribution `π`, `π` is the unique stationary distribution (`main.tex:257-262`). -/
theorem eq_of_isStationary_of_isReversible_of_isIrreducible {Ω : Type*} [Finite Ω] [Nonempty Ω]
    {P : MarkovChain Ω} {π π' : PMF Ω}
    (hrev : P.IsReversible π) (hpos : ∀ x, 0 < π x) (hirr : IsIrreducible P)
    (hπ' : P.IsStationary π') : π' = π := by
  have : Fintype Ω := Fintype.ofFinite Ω
  let f : Ω → ℝ := fun x => (π' x).toReal / (π x).toReal
  have hπ_pos : ∀ x, 0 < (π x).toReal := fun x =>
    ENNReal.toReal_pos (hpos x).ne' (PMF.apply_ne_top π x)
  have hharm1 : ∀ y, f y = ∑ x, (P y x).toReal * f x := by
    intro y
    have hst : (π' y).toReal = ∑ x, (π' x).toReal * (P x y).toReal := by
      have hbind : (π'.bind P y).toReal = (π' y).toReal :=
        congrArg (fun μ : PMF Ω => (μ y).toReal) hπ'
      rw [Cslib.Probability.PMF.bind_apply_toReal] at hbind
      exact hbind.symm
    have hmul : (π' y).toReal = (π y).toReal * ∑ x, (P y x).toReal * f x := by
      rw [hst, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hbal : (π x).toReal * (P x y).toReal = (π y).toReal * (P y x).toReal := by
        have hb := congrArg ENNReal.toReal (hrev x y)
        rwa [ENNReal.toReal_mul, ENNReal.toReal_mul] at hb
      dsimp only [f]
      have hxne : (π x).toReal ≠ 0 := (hπ_pos x).ne'
      calc (π' x).toReal * (P x y).toReal
          = (π' x).toReal / (π x).toReal * ((π x).toReal * (P x y).toReal) := by
              field_simp [hxne]
        _ = (π' x).toReal / (π x).toReal * ((π y).toReal * (P y x).toReal) := by rw [hbal]
        _ = (π y).toReal * ((P y x).toReal * ((π' x).toReal / (π x).toReal)) := by ring
    dsimp only [f]
    rw [hmul, mul_div_cancel_left₀ _ (hπ_pos y).ne']
  have hharm : ∀ t y, f y = ∑ x, ((P ^ t) y x).toReal * f x := by
    intro t
    induction t with
    | zero =>
      intro y
      classical
      simp [apply_ite ENNReal.toReal]
    | succ t ih =>
      intro y
      calc f y = ∑ z, (P y z).toReal * f z := hharm1 y
        _ = ∑ z, (P y z).toReal * ∑ x, ((P ^ t) z x).toReal * f x :=
            Finset.sum_congr rfl fun z _ => by rw [ih z]
        _ = ∑ x, (∑ z, (P y z).toReal * ((P ^ t) z x).toReal) * f x := by
            simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
            exact Finset.sum_comm
        _ = ∑ x, ((P ^ (t + 1)) y x).toReal * f x := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [MarkovChain.pow_succ_apply', Cslib.Probability.PMF.bind_apply_toReal]
  obtain ⟨x₀, -, hmax⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have hconst : ∀ x, f x = f x₀ := by
    intro x
    obtain ⟨t, ht⟩ := (isIrreducible_iff.mp hirr) x₀ x
    have hsum0 : ∑ z, ((P ^ t) x₀ z).toReal * (f x₀ - f z) = 0 := by
      have h1 := hharm t x₀
      have htot : ∑ z, ((P ^ t) x₀ z).toReal = 1 := Cslib.Probability.PMF.sum_toReal ((P ^ t) x₀)
      calc ∑ z, ((P ^ t) x₀ z).toReal * (f x₀ - f z)
          = (∑ z, ((P ^ t) x₀ z).toReal) * f x₀ - ∑ z, ((P ^ t) x₀ z).toReal * f z := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
        _ = 1 * f x₀ - f x₀ := by rw [htot, ← h1]
        _ = 0 := by ring
    have hnonneg : ∀ z ∈ Finset.univ, 0 ≤ ((P ^ t) x₀ z).toReal * (f x₀ - f z) := fun z _ =>
      mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (hmax z (Finset.mem_univ z)))
    have hx0 : ((P ^ t) x₀ x).toReal * (f x₀ - f x) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 x (Finset.mem_univ x)
    have hpt_pos : 0 < ((P ^ t) x₀ x).toReal :=
      ENNReal.toReal_pos ht.ne' (PMF.apply_ne_top _ _)
    have hdiff : f x₀ - f x = 0 := (mul_eq_zero.mp hx0).resolve_left hpt_pos.ne'
    linarith
  have hmul_eq : ∀ x, (π' x).toReal = f x₀ * (π x).toReal := by
    intro x
    have hx := hconst x
    dsimp only [f] at hx
    exact (div_eq_iff (hπ_pos x).ne').mp hx
  have hf1 : f x₀ = 1 := by
    have h1 : ∑ x, (π' x).toReal = 1 := Cslib.Probability.PMF.sum_toReal π'
    have h2 : ∑ x, (π x).toReal = 1 := Cslib.Probability.PMF.sum_toReal π
    calc f x₀ = f x₀ * ∑ x, (π x).toReal := by rw [h2, mul_one]
      _ = ∑ x, f x₀ * (π x).toReal := Finset.mul_sum _ _ _
      _ = ∑ x, (π' x).toReal := Finset.sum_congr rfl fun x _ => (hmul_eq x).symm
      _ = 1 := h1
  ext x
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top π' x) (PMF.apply_ne_top π x),
    hmul_eq x, hf1, one_mul]

/-- **Section 4, Lemma 1 (`main.tex:351-353`)**: For every finite graph `G` with at least one edge
and every fugacity `λ > 0`, the matching Glauber dynamics `glauberChain` is ergodic (irreducible
and aperiodic), reversible with respect to the Gibbs distribution `gibbsPMF`, and has `gibbsPMF`
as its unique stationary distribution. -/
theorem lemma_ergodic_stationary {lam : ℝ} (hlam : 0 < lam) (hE : G.edgeFinset.Nonempty) :
    IsErgodic (glauberChain G lam hlam hE) ∧
    (glauberChain G lam hlam hE).IsReversible (gibbsPMF G lam hlam) ∧
    (glauberChain G lam hlam hE).IsStationary (gibbsPMF G lam hlam) ∧
    ∀ π' : PMF (Matching G),
      (glauberChain G lam hlam hE).IsStationary π' → π' = gibbsPMF G lam hlam :=
  ⟨glauberChain_isErgodic G hlam hE,
   glauberChain_isReversible G hlam hE,
   glauberChain_isStationary G hlam hE,
   fun _ hπ' => eq_of_isStationary_of_isReversible_of_isIrreducible
     (glauberChain_isReversible G hlam hE) (gibbsPMF_apply_pos G hlam)
     (glauberChain_isIrreducible G hlam hE) hπ'⟩

end GlauberProperties

/-! ### Path Metric Property of Symmetric-Difference Distance and Bubley–Dyer (Theorem 2) -/

section PathCouplingSection

/-- The symmetric-difference metric `Φ(σ, η) = |σ ⊕ η|` is a path metric on `Matching G` with
neighbor relation `Φ(σ, η) = 1` (`main.tex:495-498`). -/
theorem isPathMetric_symmDiffCard {V : Type*} (G : SimpleGraph V) :
    MarkovChain.IsPathMetric (fun σ η : Matching G => Matching.symmDiffCard σ η = 1)
      (fun σ η : Matching G => (Matching.symmDiffCard σ η : ℝ)) where
  self σ := by simp [Matching.symmDiffCard_self]
  one_le σ η hne := by
    have hpos : 0 < Matching.symmDiffCard σ η :=
      Nat.pos_of_ne_zero (fun h => hne (Matching.symmDiffCard_eq_zero_iff.mp h))
    exact_mod_cast hpos
  exists_step σ η hne := by
    classical
    by_cases hsub : (σ.edges \ η.edges).Nonempty
    · obtain ⟨e, he⟩ := hsub
      have heσ : e ∈ σ.edges := (Finset.mem_sdiff.mp he).1
      have heη : e ∉ η.edges := (Finset.mem_sdiff.mp he).2
      refine ⟨σ.erase e, ?_, ?_, ?_⟩
      · have hsd : symmDiff σ.edges (σ.erase e).edges = {e} := by
          ext e'
          simp only [Finset.mem_symmDiff, Matching.mem_erase_edges, Finset.mem_singleton]
          by_cases h' : e' = e
          · subst h'; simp [heσ]
          · simp [h']
        rw [Matching.symmDiffCard_eq, hsd, Finset.card_singleton]
      · intro heq
        have : e ∉ σ.edges := by rw [heq]; simp
        exact this heσ
      · have hsd1 : symmDiff σ.edges (σ.erase e).edges = {e} := by
          ext e'
          simp only [Finset.mem_symmDiff, Matching.mem_erase_edges, Finset.mem_singleton]
          by_cases h' : e' = e
          · subst h'; simp [heσ]
          · simp [h']
        have hsd2 : symmDiff (σ.erase e).edges η.edges = (symmDiff σ.edges η.edges).erase e := by
          ext e'
          simp only [Finset.mem_symmDiff, Matching.mem_erase_edges, Finset.mem_erase]
          by_cases h' : e' = e
          · subst h'; simp [heη]
          · simp [h']
        have he_in : e ∈ symmDiff σ.edges η.edges :=
          Finset.mem_symmDiff.mpr (Or.inl ⟨heσ, heη⟩)
        rw [Matching.symmDiffCard_eq, Matching.symmDiffCard_eq, Matching.symmDiffCard_eq,
          hsd1, hsd2, Finset.card_singleton]
        have hcard : ((symmDiff σ.edges η.edges).erase e).card + 1 =
            (symmDiff σ.edges η.edges).card := Finset.card_erase_add_one he_in
        exact_mod_cast (show 1 + ((symmDiff σ.edges η.edges).erase e).card ≤
          (symmDiff σ.edges η.edges).card by omega)
    · have hsub' : σ.edges ⊆ η.edges := Finset.sdiff_eq_empty_iff_subset.mp
        (Finset.not_nonempty_iff_eq_empty.mp hsub)
      have hne_sdiff : (η.edges \ σ.edges).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub2 : η.edges ⊆ σ.edges := Finset.sdiff_eq_empty_iff_subset.mp hemp
        exact hne (Matching.ext (Finset.Subset.antisymm hsub' hsub2))
      obtain ⟨e, he⟩ := hne_sdiff
      have heη : e ∈ η.edges := (Finset.mem_sdiff.mp he).1
      have heσ : e ∉ σ.edges := (Finset.mem_sdiff.mp he).2
      have hins : σ.CanInsert e := Matching.canInsert_iff.mpr
        ⟨η.mem_edgeSet heη, fun e' he' hne' v hv hv' =>
          η.disjoint_endpoints heη (hsub' he') hne'.symm v hv hv'⟩
      refine ⟨σ.tryInsert e, ?_, ?_, ?_⟩
      · have hsd : symmDiff σ.edges (σ.tryInsert e).edges = {e} := by
          ext e'
          simp only [Finset.mem_symmDiff, Matching.mem_tryInsert_edges_of_canInsert hins,
            Finset.mem_singleton]
          by_cases h' : e' = e
          · subst h'; simp [heσ]
          · simp [h']
        rw [Matching.symmDiffCard_eq, hsd, Finset.card_singleton]
      · intro heq
        have : e ∈ σ.edges := by
          rw [heq]
          exact (Matching.mem_tryInsert_edges_of_canInsert hins).mpr (Or.inl rfl)
        exact heσ this
      · have hsd1 : symmDiff σ.edges (σ.tryInsert e).edges = {e} := by
          ext e'
          simp only [Finset.mem_symmDiff, Matching.mem_tryInsert_edges_of_canInsert hins,
            Finset.mem_singleton]
          by_cases h' : e' = e
          · subst h'; simp [heσ]
          · simp [h']
        have hsd2 : symmDiff (σ.tryInsert e).edges η.edges =
            (symmDiff σ.edges η.edges).erase e := by
          ext e'
          simp only [Finset.mem_symmDiff, Matching.mem_tryInsert_edges_of_canInsert hins,
            Finset.mem_erase]
          by_cases h' : e' = e
          · subst h'; simp [heη]
          · simp [h']
        have he_in : e ∈ symmDiff σ.edges η.edges :=
          Finset.mem_symmDiff.mpr (Or.inr ⟨heη, heσ⟩)
        rw [Matching.symmDiffCard_eq, Matching.symmDiffCard_eq, Matching.symmDiffCard_eq,
          hsd1, hsd2, Finset.card_singleton]
        have hcard : ((symmDiff σ.edges η.edges).erase e).card + 1 =
            (symmDiff σ.edges η.edges).card := Finset.card_erase_add_one he_in
        exact_mod_cast (show 1 + ((symmDiff σ.edges η.edges).erase e).card ≤
          (symmDiff σ.edges η.edges).card by omega)

/-- **Section 5.1, Theorem 2 (`\label{bd97}`, `main.tex:392-403`, ceiling form for all `D ≥ 1`)**:
Bubley–Dyer path coupling mixing-time upper bound at threshold `1 / (2e)`, instantiated directly
from `Cslib.Probability.MarkovChain.IsStationary.mixingTime_le_of_pathCoupling`. -/
theorem theorem_bubley_dyer_path_coupling_ceil {Ω : Type*} [Fintype Ω]
    {P : MarkovChain Ω} {π : PMF Ω} (hπ : P.IsStationary π)
    {N : Ω → Ω → Prop} {Φ : Ω → Ω → ℕ}
    (hΦ : MarkovChain.IsPathMetric N (fun x y => (Φ x y : ℝ)))
    {D : ℕ} (hDpos : 1 ≤ D) (hD : ∀ x y, Φ x y ≤ D)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hc : ∀ x y, N x y → ∃ ω : PMF (Ω × Ω),
      ω.map Prod.fst = P x ∧ ω.map Prod.snd = P y ∧
      ∑ p, (ω p).toReal * (Φ p.1 p.2 : ℝ) ≤ β * (Φ x y : ℝ)) :
    paperMixingTime P π ≤ (⌈Real.log (2 * Real.exp 1 * D) / (1 - β)⌉₊ : ℕ) := by
  have hα : 0 < 1 - β := sub_pos.mpr hβ1
  have hβα : β ≤ Real.exp (-(1 - β)) := by
    have h := Real.add_one_le_exp (-(1 - β))
    linarith
  have hD0 : (0 : ℝ) < D := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hlog : Real.log (D : ℝ) - Real.log paperMixThreshold =
      Real.log (2 * Real.exp 1 * D) := by
    rw [paperMixThreshold_eq, one_div, Real.log_inv, sub_neg_eq_add,
      ← Real.log_mul hD0.ne' (by positivity), mul_comm (D : ℝ)]
  rw [paperMixingTime_eq, ← hlog]
  exact hπ.mixingTime_le_of_pathCoupling hΦ hβ0 hα hβα hc hD0
    (fun x y => by exact_mod_cast hD x y) paperMixThreshold_pos

/-- Elementary logarithmic inequality `2 (x - 1) / (x + 1) ≤ log x` for `1 ≤ x`. -/
private theorem two_mul_sub_div_add_le_log {x : ℝ} (hx : 1 ≤ x) :
    2 * (x - 1) / (x + 1) ≤ Real.log x := by
  let g : ℝ → ℝ := fun t => Real.log t - 2 * (t - 1) / (t + 1)
  have hderiv : ∀ t ∈ Set.Ici (1 : ℝ), HasDerivAt g (t⁻¹ - 4 / (t + 1) ^ 2) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [Set.mem_Ici.mp ht]
    have ht1 : t + 1 ≠ 0 := by linarith [Set.mem_Ici.mp ht]
    have h1 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0
    have hnum : HasDerivAt (fun s : ℝ => 2 * (s - 1)) 2 t := by
      simpa using ((hasDerivAt_id t).sub_const 1).const_mul 2
    have hden : HasDerivAt (fun s : ℝ => s + 1) 1 t := (hasDerivAt_id t).add_const 1
    have hq := hnum.div hden ht1
    convert h1.sub hq using 1
    field_simp [ht1]
    ring
  have hmono : MonotoneOn g (Set.Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht_ge : 1 ≤ t := interior_subset ht
      rw [(hderiv t ht_ge).deriv]
      have ht_pos : 0 < t := by linarith
      have ht1_pos : 0 < t + 1 := by linarith
      rw [sub_nonneg, div_le_iff₀ (pow_pos ht1_pos 2),
        show t⁻¹ * (t + 1) ^ 2 = (t + 1) ^ 2 / t by ring, le_div_iff₀ ht_pos]
      nlinarith
  have h1 : g 1 ≤ g x := hmono (le_refl 1) hx hx
  dsimp only [g] at h1
  simp only [Real.log_one, sub_self, mul_zero, zero_div, sub_nonneg] at h1
  exact h1

/-- **Section 5.1, Theorem 2 (`\label{bd97}`, `main.tex:392-403`, literal ceiling-free form for
`D ≥ 2`)**: When the integer-valued path metric has diameter `D ≥ 2` (such as `D = 2n` in Lemma 3),
the mixing time satisfies the literal real inequality `T_{mix} ≤ log(2eD) / (1 - β)`. -/
theorem theorem_bubley_dyer_path_coupling {Ω : Type*} [Fintype Ω]
    {P : MarkovChain Ω} {π : PMF Ω} (hπ : P.IsStationary π)
    {N : Ω → Ω → Prop} {Φ : Ω → Ω → ℕ}
    (hΦ : MarkovChain.IsPathMetric N (fun x y => (Φ x y : ℝ)))
    {D : ℕ} (hD2 : 2 ≤ D) (hD : ∀ x y, Φ x y ≤ D)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hc : ∀ x y, N x y → ∃ ω : PMF (Ω × Ω),
      ω.map Prod.fst = P x ∧ ω.map Prod.snd = P y ∧
      ∑ p, (ω p).toReal * (Φ p.1 p.2 : ℝ) ≤ β * (Φ x y : ℝ)) :
    ∃ t : ℕ, paperMixingTime P π = t ∧ (t : ℝ) ≤ Real.log (2 * Real.exp 1 * D) / (1 - β) := by
  have hD_ge2 : (2 : ℝ) ≤ D := by exact_mod_cast hD2
  have hD_pos : (0 : ℝ) < D := by linarith
  have he_lt3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hlog4 : 1 < Real.log 4 := by
    have hlt : Real.exp 1 < 4 := by linarith
    have := Real.log_lt_log (Real.exp_pos 1) hlt
    rwa [Real.log_exp] at this
  have hlogD_gt2 : 2 < Real.log (2 * Real.exp 1 * D) := by
    have h4e : 4 * Real.exp 1 ≤ 2 * Real.exp 1 * D := by
      have hexp := Real.exp_pos 1
      nlinarith
    have hle := Real.log_le_log (by positivity) h4e
    rw [Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp] at hle
    linarith
  rcases hβ0.eq_or_lt with rfl | hβ_pos
  · have hdist1 : P.distToStationary π 1 ≤ paperMixThreshold := by
      have h1 := hπ.distToStationary_le_of_pathCoupling hΦ le_rfl hc (D := (D : ℝ))
        (fun x y => by exact_mod_cast hD x y) 1
      simp only [pow_one, zero_mul] at h1
      exact h1.trans paperMixThreshold_pos.le
    have hle1 : paperMixingTime P π ≤ (1 : ℕ) := by
      rw [paperMixingTime_eq]
      exact P.mixingTime_le_of_distToStationary_le hdist1
    obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top 1) hle1)
    have ht1 : t ≤ 1 := ENat.natCast_le_natCast.mp (ht ▸ hle1)
    refine ⟨t, ht.symm, ?_⟩
    have ht_real : (t : ℝ) ≤ 1 := by exact_mod_cast ht1
    rw [sub_zero, div_one]
    linarith
  · have hneglog_pos : 0 < -Real.log β := neg_pos.mpr (Real.log_neg hβ_pos hβ1)
    have hgap : (1 / 2 : ℝ) ≤ 1 / (1 - β) - 1 / (-Real.log β) := by
      have h1β : 0 < 1 - β := sub_pos.mpr hβ1
      have hinv : 1 ≤ β⁻¹ := (one_le_inv₀ hβ_pos).mpr hβ1.le
      have hineq := two_mul_sub_div_add_le_log hinv
      rw [Real.log_inv] at hineq
      have hfrac : 2 * (β⁻¹ - 1) / (β⁻¹ + 1) = 2 * (1 - β) / (1 + β) := by
        field_simp [hβ_pos.ne']
      rw [hfrac] at hineq
      have h1pβ : 0 < 1 + β := by linarith
      have hstep : 1 / (-Real.log β) ≤ (1 + β) / (2 * (1 - β)) := by
        rw [div_le_div_iff₀ hneglog_pos (by positivity)]
        have := (div_le_iff₀ h1pβ).mp hineq
        nlinarith
      have halg : 1 / (1 - β) - (1 + β) / (2 * (1 - β)) = 1 / 2 := by
        field_simp [h1β.ne']
        ring
      linarith
    set s : ℕ := ⌈Real.log (2 * Real.exp 1 * D) / (-Real.log β)⌉₊
    have hs_dist : P.distToStationary π s ≤ paperMixThreshold := by
      have hpc := hπ.distToStationary_le_of_pathCoupling hΦ hβ_pos.le hc (D := (D : ℝ))
        (fun x y => by exact_mod_cast hD x y) s
      refine hpc.trans ?_
      have hs_ge : Real.log (2 * Real.exp 1 * D) ≤ (s : ℝ) * (-Real.log β) :=
        (div_le_iff₀ hneglog_pos).mp (Nat.le_ceil _)
      have hexp := Real.exp_le_exp.mpr hs_ge
      rw [Real.exp_log (by positivity)] at hexp
      have hpow : Real.exp ((s : ℝ) * (-Real.log β)) = (β ^ s)⁻¹ := by
        rw [mul_neg, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hβ_pos]
      rw [hpow, ← one_div, le_div_iff₀ (pow_pos hβ_pos s)] at hexp
      rw [paperMixThreshold_eq, le_div_iff₀ (by positivity)]
      nlinarith
    have hle_s : paperMixingTime P π ≤ (s : ℕ) := by
      rw [paperMixingTime_eq]
      exact P.mixingTime_le_of_distToStationary_le hs_dist
    obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top s) hle_s)
    have ht_le_s : (t : ℝ) ≤ (s : ℝ) := by
      exact_mod_cast ENat.natCast_le_natCast.mp (ht ▸ hle_s)
    have hs_lt : (s : ℝ) < Real.log (2 * Real.exp 1 * D) / (-Real.log β) + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (by linarith) hneglog_pos.le)
    have hcomb : Real.log (2 * Real.exp 1 * D) / (-Real.log β) + 1 ≤
        Real.log (2 * Real.exp 1 * D) / (1 - β) := by
      have hmul : (1 : ℝ) ≤
          Real.log (2 * Real.exp 1 * D) * (1 / (1 - β) - 1 / (-Real.log β)) := by
        nlinarith
      have hrew : Real.log (2 * Real.exp 1 * D) * (1 / (1 - β) - 1 / (-Real.log β)) =
          Real.log (2 * Real.exp 1 * D) / (1 - β) -
          Real.log (2 * Real.exp 1 * D) / (-Real.log β) := by ring
      linarith
    exact ⟨t, ht.symm, by linarith⟩

end PathCouplingSection

/-! ### Stationary Gibbs Mass on Maximum Matchings (Sound Component of Theorem 3) -/

section StationaryMaxMatching

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- For `λ ≥ 2 ^ |E|`, the Gibbs distribution puts strictly more than `1 / 2` probability mass on
maximum matchings (`main.tex:549-587`). -/
theorem gibbs_probMaxMatching_gt_half (hE : G.edgeFinset.Nonempty)
    {lam : ℝ} (hlam_ge : (2 : ℝ) ^ G.edgeFinset.card ≤ lam) :
    (1 / 2 : ℝ) < probMaxMatching G (gibbsPMF G lam (lt_of_lt_of_le (by positivity) hlam_ge)) := by
  have hlam : 0 < lam := lt_of_lt_of_le (by positivity) hlam_ge
  have hZ : 0 < partitionFn G lam := partitionFn_pos G hlam
  set k := Matching.maxMatchingSize G
  have hk_pos : 0 < k := Matching.maxMatchingSize_pos_of_edgeFinset_nonempty hE
  obtain ⟨Mmax, hMmax⟩ := Matching.exists_isMaxMatching G
  have hnonmax_card :
      (Finset.univ.filter fun M : Matching G => ¬ M.card = k).card < 2 ^ G.edgeFinset.card := by
    have htot : Fintype.card (Matching G) ≤ 2 ^ G.edgeFinset.card := by
      let f : Matching G → G.edgeFinset.powerset := fun M =>
        ⟨M.edges, Finset.mem_powerset.mpr fun e he => (G.mem_edgeFinset).mpr (M.mem_edgeSet he)⟩
      have hf : Function.Injective f := fun _ _ h => Matching.ext (congrArg Subtype.val h)
      calc Fintype.card (Matching G)
          ≤ Fintype.card G.edgeFinset.powerset := Fintype.card_le_of_injective f hf
        _ = 2 ^ G.edgeFinset.card := by simp [Fintype.card_coe]
    have hlt : (Finset.univ.filter fun M : Matching G => ¬ M.card = k).card <
        (Finset.univ : Finset (Matching G)).card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
      intro heq
      have hmem : Mmax ∈ Finset.univ.filter (fun M : Matching G => ¬ M.card = k) := by
        rw [heq]; exact Finset.mem_univ _
      exact (Finset.mem_filter.mp hmem).2 hMmax.eq_card
    exact lt_of_lt_of_le hlt (by simpa using htot)
  have hlam_ge1 : 1 ≤ lam := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) hlam_ge
  have hnonmax_sum :
      (∑ M ∈ Finset.univ.filter (fun M : Matching G => ¬ M.card = k), lam ^ M.card) < lam ^ k := by
    have hbound : ∀ M ∈ Finset.univ.filter (fun M : Matching G => ¬ M.card = k),
        lam ^ M.card ≤ lam ^ (k - 1) := by
      intro M hM
      have hne : M.card ≠ k := (Finset.mem_filter.mp hM).2
      have hle : M.card ≤ k := Matching.card_le_maxMatchingSize M
      have hle' : M.card ≤ k - 1 := by omega
      exact pow_le_pow_right₀ hlam_ge1 hle'
    calc ∑ M ∈ Finset.univ.filter (fun M : Matching G => ¬ M.card = k), lam ^ M.card
        ≤ ∑ _M ∈ Finset.univ.filter (fun M : Matching G => ¬ M.card = k), lam ^ (k - 1) :=
          Finset.sum_le_sum hbound
      _ = ((Finset.univ.filter (fun M : Matching G => ¬ M.card = k)).card : ℝ) * lam ^ (k - 1) := by
          simp
      _ < ((2 : ℝ) ^ G.edgeFinset.card) * lam ^ (k - 1) := by
          refine mul_lt_mul_of_pos_right ?_ (pow_pos hlam _)
          exact_mod_cast hnonmax_card
      _ ≤ lam * lam ^ (k - 1) := mul_le_mul_of_nonneg_right hlam_ge (pow_nonneg hlam.le _)
      _ = lam ^ k := by
          rw [← pow_succ', Nat.sub_add_cancel hk_pos]
  have hmax_sum :
      lam ^ k ≤ ∑ M ∈ Finset.univ.filter (fun M : Matching G => M.card = k), lam ^ M.card := by
    have hmem : Mmax ∈ Finset.univ.filter (fun M : Matching G => M.card = k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMmax.eq_card⟩
    have hle := Finset.single_le_sum (f := fun M : Matching G => lam ^ M.card)
      (fun M _ => pow_nonneg hlam.le M.card) hmem
    rwa [hMmax.eq_card] at hle
  have hsplit : partitionFn G lam =
      (∑ M ∈ Finset.univ.filter (fun M : Matching G => M.card = k), lam ^ M.card) +
      (∑ M ∈ Finset.univ.filter (fun M : Matching G => ¬ M.card = k), lam ^ M.card) := by
    rw [partitionFn_eq_sum, Finset.sum_filter_add_sum_filter_not]
  have hprob : probMaxMatching G (gibbsPMF G lam hlam) =
      (∑ M ∈ Finset.univ.filter (fun M : Matching G => M.card = k), lam ^ M.card) /
        partitionFn G lam := by
    rw [probMaxMatching_eq_sum, ← Finset.sum_filter, Finset.sum_div]
    exact Finset.sum_congr rfl fun M _ => gibbsPMF_apply_toReal G hlam M
  rw [hprob, lt_div_iff₀ hZ]
  linarith

/-- Sound post-mixing guarantee of Theorem 3 (`\label{prob}`, `main.tex:533-587`): if the Glauber
walk with `λ = 2 ^ |E|` is run for at least `T_{mix}` steps from any initial matching `σ₀`, it
ends on a maximum matching with probability at least `20 / 189`. -/
theorem probMaxMatching_ge_of_mixingTime_le (hE : G.edgeFinset.Nonempty)
    (steps : ℕ) (σ₀ : Matching G)
    (hmix : paperMixingTime
      (glauberChain G ((2 : ℝ) ^ G.edgeFinset.card) (by positivity) hE)
      (gibbsPMF G ((2 : ℝ) ^ G.edgeFinset.card) (by positivity)) ≤ steps) :
    (20 / 189 : ℝ) ≤ probMaxMatching G (randMatchingDist G hE steps σ₀) := by
  set lam : ℝ := (2 : ℝ) ^ G.edgeFinset.card
  have hlam : 0 < lam := by positivity
  set P := glauberChain G lam hlam hE
  set π := gibbsPMF G lam hlam
  have hstat : P.IsStationary π := glauberChain_isStationary G hlam hE
  rw [paperMixingTime_eq] at hmix
  have hdt : P.distToStationary π steps ≤ paperMixThreshold :=
    (hstat.mixingTime_le_iff paperMixThreshold steps).mp hmix
  have hdist : dist ((P ^ steps) σ₀) π ≤ paperMixThreshold :=
    (P.dist_le_distToStationary π steps σ₀).trans hdt
  have habs := abs_probMaxMatching_sub_le_dist G ((P ^ steps) σ₀) π
  have hgibbs := gibbs_probMaxMatching_gt_half G hE (le_refl lam)
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hinv_e : 1 / Real.exp 1 < 10 / 27 := by
    rw [div_lt_div_iff₀ (Real.exp_pos 1) (by norm_num)]
    linarith
  have hthresh : 2 * paperMixThreshold = 1 / Real.exp 1 := by
    rw [paperMixThreshold_eq]
    field_simp [(Real.exp_pos 1).ne']
  rw [randMatchingDist_eq]
  have hdiff : probMaxMatching G π - probMaxMatching G ((P ^ steps) σ₀) ≤ 1 / Real.exp 1 := by
    have := (abs_le.mp habs).1
    linarith
  linarith

end StationaryMaxMatching

end Papers.arxiv_1107_2482
