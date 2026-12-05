module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahar Nevo, Xuecheng Pang, "A Non explicit
   counterexample to a problem of quasi-normality", arXiv:1111.0841 (v1),
   https://arxiv.org/abs/1111.0841. Original paper copyright (c) 2011 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1111_0841.Counterexample

/-!
# Section 4 Remarks and Stronger Quotient Counterexample (`arXiv:1111.0841`)

This module formalizes the mathematical content of Section 4 (*"Some Remarks"*, `main.tex`, lines
483–501) of Nevo and Pang (`arXiv:1111.0841v1`, 2011-11-03) under standard Lean axioms:

* **Title explanation (Remark 1, `main.tex` lines 485–488)**:
  *"We have not obtained an explicit formula for $f_n$, and this explains the title of this
  paper."* This is a terminological note explaining why the construction is called *"non explicit"*:
  for general $n \ge 1$, the polynomial $p_n$ (`nevoPangP n`) is obtained via Hermite interpolation
  (`Polynomial.hermiteInterpolant`) rather than given by a closed-form coefficient formula in $n$
  (for small fixed $n$, `nevoPangP_one_eq_zero` in `Papers.arxiv_1111_0841.HermiteConstruction` and
  `nevoPangP_two_eq` in `Papers.arxiv_1111_0841.Errata` exhibit the explicit polynomials $p_1 = 0$
  and $p_2(X) = -\frac{1}{4}(X^2 - 1) + \frac{3}{32}(X^2 - 1)^2 - \frac{5}{96}(X^2 - 1)^3$).
* **Stronger quotient counterexample (Remark 2, `main.tex` lines 490–494)**:
  *"We have shown in fact a stronger counterexample: The condition that
  $\{f'' / f^3 : f \in \mathcal{F}\}$ is locally uniformly bounded does not imply quasi-normality
  of the family $\mathcal{F}$."* Because every zero of $f_n = a_n h_n$ ($n \ge 1$) is a simple zero
  at an $n$-th root of unity where $f_n''$, $f_n'''$, and $f_n^{(4)}$ all vanish, the quotient
  $f_n'' / f_n^3$ has removable singularities at every zero of $f_n$ and extends to the entire
  holomorphic function `nevoPangFEntireQuot n`. Both the holomorphic extensions
  `nevoPangFEntireQuot (k + 1)` and the pointwise quotients
  `iteratedDeriv 2 (nevoPangF (k + 1)) z / nevoPangF (k + 1) z ^ 3` are uniformly bounded by `1` on
  $\overline{\Delta}(0, 2)$ (hence locally uniformly bounded on $\Delta(0, 2)$), rather than merely
  bounded through zero-division at the roots of unity, while `nevoPangFamily` fails to be
  quasi-normal on $\Delta(0, 2)$.
* **Open problem note (Remark 3, `main.tex` lines 496–501)**:
  *"An interesting open problem is to find a differential inequality (maybe of the sort that was
  mentioned in this paper) that implies quasi-normality and does not imply normality."* Because the
  admissible class of nonlinear meromorphic differential inequalities is left informal and
  open-ended rather than specified as a fixed mathematical predicate, this remark is documented in
  prose rather than encoded via an artificial proxy type (by contrast, the linear vanishing
  condition $f^{(k)} \equiv 0$ discussed at `main.tex` lines 244–249 characterizes
  `Complex.boundedDegreePolySphereFamily (k - 1)`, which for $k \ge 2$ has exact quasi-normality
  order $k - 1$ and is not normal on nonempty open planar sets by
  `Complex.isQuasiNormalOfExactOrderOn_boundedDegreePolySphereFamily_sub_one`).

## Main declarations

* `Papers.arxiv_1111_0841.nevoPangFEntireQuot`, `Papers.arxiv_1111_0841.nevoPangQuotFamily`:
  the entire holomorphic extension of $f_n'' / f_n^3$ across the $n$-th roots of unity and the
  corresponding family $\{f_{k+1}'' / f_{k+1}^3 : k \in \mathbb{N}\}$ of entire functions.
* `Papers.arxiv_1111_0841.nevoPangFEntireQuot_differentiable`,
  `Papers.arxiv_1111_0841.iteratedDeriv_two_nevoPangF_div_pow_three_eq`,
  `Papers.arxiv_1111_0841.nevoPangFEntireQuot_one`,
  `Papers.arxiv_1111_0841.norm_nevoPangFEntireQuot_le_one`,
  `Papers.arxiv_1111_0841.locallyBounded_nevoPangQuotFamily_ball`: entirety, agreement with
  $f_n'' / f_n^3$ away from the zeros of $f_n$, vanishing at $n = 1$, uniform bound `≤ 1` on
  $\overline{\Delta}(0, 2)$, and local uniform boundedness on $\Delta(0, 2)$.
* `Papers.arxiv_1111_0841.nevoPang_remark2_stronger_counterexample_seq`,
  `Papers.arxiv_1111_0841.nevoPang_remark2_stronger_counterexample_family`,
  `Papers.arxiv_1111_0841.exists_holomorphic_seq_quotient_locallyBounded_not_quasiNormal`:
  sequential, family, and existential forms of the stronger quotient counterexample (Remark 2).

## Source correspondence

* `main.tex` (`arXiv:1111.0841v1`): Section 4 (Remarks 1–3, lines 483–501).
-/

public section

namespace Papers.arxiv_1111_0841

open Complex Metric OnePoint Polynomial Set
open scoped Manifold

section StrongerCounterexample

/-- The entire holomorphic function extending $f_n''(z) / f_n(z)^3$ across the $n$-th roots of
unity, given by $a_n^{-2} \cdot \mathrm{nevoPangEntireQuot}_n(p_n)(z)$. -/
noncomputable def nevoPangFEntireQuot (n : ℕ) (z : ℂ) : ℂ :=
  ((nevoPangScale n : ℂ) ^ 2)⁻¹ * nevoPangEntireQuot n (nevoPangP n) z

/-- Definitional unfolding of `nevoPangFEntireQuot`. -/
theorem nevoPangFEntireQuot_def (n : ℕ) (z : ℂ) :
    nevoPangFEntireQuot n z =
      ((nevoPangScale n : ℂ) ^ 2)⁻¹ * nevoPangEntireQuot n (nevoPangP n) z := by rfl

/-- The family of entire holomorphic extensions of
$\{f_{k+1}'' / f_{k+1}^3 : k \in \mathbb{N}\}$. -/
noncomputable def nevoPangQuotFamily : Set (ℂ → ℂ) :=
  Set.range fun k ↦ nevoPangFEntireQuot (k + 1)

/-- Definitional unfolding of `nevoPangQuotFamily`. -/
theorem nevoPangQuotFamily_def :
    nevoPangQuotFamily = Set.range fun k ↦ nevoPangFEntireQuot (k + 1) := by rfl

/-- Membership characterization for `nevoPangQuotFamily`. -/
@[simp, grind =]
theorem mem_nevoPangQuotFamily_iff {q : ℂ → ℂ} :
    q ∈ nevoPangQuotFamily ↔ ∃ k : ℕ, q = nevoPangFEntireQuot (k + 1) := by
  rw [nevoPangQuotFamily_def, Set.mem_range]
  exact exists_congr fun _ ↦ eq_comm

/-- Entirety of `nevoPangFEntireQuot n` on `ℂ` for every `n : ℕ`. -/
theorem nevoPangFEntireQuot_differentiable (n : ℕ) :
    Differentiable ℂ (nevoPangFEntireQuot n) := by
  rw [funext (nevoPangFEntireQuot_def n)]
  exact (nevoPangEntireQuot_differentiable n (nevoPangP n)).const_mul _

/-- For every `n ≥ 1` and every `z : ℂ` with `nevoPangF n z ≠ 0`, the quotient
`f_n''(z) / f_n(z)^3` coincides with the entire function `nevoPangFEntireQuot n z`. -/
theorem iteratedDeriv_two_nevoPangF_div_pow_three_eq {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : nevoPangF n z ≠ 0) :
    iteratedDeriv 2 (nevoPangF n) z / nevoPangF n z ^ 3 = nevoPangFEntireQuot n z := by
  have hzn : z ^ n ≠ 1 := mt nevoPangF_eq_zero_iff.mpr hz
  have ha_ne : (nevoPangScale n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (nevoPangScale_ne_zero n)
  have hh_ne : nevoPangH n (nevoPangP n) z ≠ 0 := mt nevoPangH_eq_zero_iff.mp hzn
  rw [nevoPangFEntireQuot_def, ← iteratedDeriv_two_nevoPangH_div_pow_three_eq hn hzn,
    iteratedDeriv_two_nevoPangF, nevoPangF_def, mul_pow]
  field_simp [ha_ne, hh_ne]

/-- At `n = 1`, `nevoPangFEntireQuot 1` vanishes identically on `ℂ`. -/
@[simp, grind =]
theorem nevoPangFEntireQuot_one (z : ℂ) : nevoPangFEntireQuot 1 z = 0 := by
  have hderiv2 : nevoPangDeriv2Poly 1 (nevoPangP 1) = 0 := by
    rw [nevoPangDeriv2Poly_def, nevoPangP_one_eq_zero, nevoPangGPoly_def]
    simp [Function.iterate_succ_apply]
  rw [nevoPangFEntireQuot_def, nevoPangEntireQuot_def, hderiv2, Polynomial.zero_divByMonic,
    eval_zero, zero_mul, mul_zero]

/-- Uniform bound `‖nevoPangFEntireQuot n z‖ ≤ 1` on `closedBall (0 : ℂ) 2` for every `n ≥ 1`. -/
theorem norm_nevoPangFEntireQuot_le_one {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 2) :
    ‖nevoPangFEntireQuot n z‖ ≤ 1 := by
  have ha_pos : 0 < nevoPangScale n := nevoPangScale_pos n
  rw [nevoPangFEntireQuot_def, norm_mul, norm_inv, norm_pow, norm_real,
    Real.norm_of_nonneg ha_pos.le]
  calc
    (nevoPangScale n ^ 2)⁻¹ * ‖nevoPangEntireQuot n (nevoPangP n) z‖
      ≤ (nevoPangScale n ^ 2)⁻¹ * nevoPangConst n (nevoPangP n) :=
        mul_le_mul_of_nonneg_left (norm_nevoPangEntireQuot_le_const hn hz) (by positivity)
    _ = nevoPangConst n (nevoPangP n) / nevoPangScale n ^ 2 := by ring
    _ ≤ 1 := nevoPangConst_div_scale_sq_le_one n

/-- Local uniform boundedness of the holomorphic quotient family `nevoPangQuotFamily` on
`ball (0 : ℂ) 2`. -/
theorem locallyBounded_nevoPangQuotFamily_ball :
    ∀ K ⊆ ball (0 : ℂ) 2, IsCompact K → ∃ M : ℝ, ∀ q ∈ nevoPangQuotFamily, ∀ z ∈ K, ‖q z‖ ≤ M :=
  fun K hKB _ ↦ ⟨1, by
    intro q hq z hzK
    obtain ⟨k, rfl⟩ := mem_nevoPangQuotFamily_iff.mp hq
    exact norm_nevoPangFEntireQuot_le_one (Nat.succ_le_succ (Nat.zero_le k))
      (ball_subset_closedBall (hKB hzK))⟩

/-- Stronger quotient counterexample (sequential form): for the sequence `k ↦ nevoPangF (k + 1)`
of entire holomorphic functions, the quotients `f_{k+1}'' / f_{k+1}^3` extend across the zeros of
`f_{k+1}` to the entire functions `nevoPangFEntireQuot (k + 1)`, both the holomorphic extensions
and the pointwise quotients are uniformly bounded by `1` (hence locally uniformly bounded) on
`ball (0 : ℂ) 2`, yet `k ↦ (nevoPangF (k + 1) · : ℂ → OnePoint ℂ)` is not quasi-normal on
`ball (0 : ℂ) 2`. -/
theorem nevoPang_remark2_stronger_counterexample_seq :
    (∀ k : ℕ, Differentiable ℂ (nevoPangF (k + 1))) ∧
      (∀ k : ℕ, Differentiable ℂ (nevoPangFEntireQuot (k + 1))) ∧
      (∀ k : ℕ, ∀ z : ℂ, nevoPangF (k + 1) z ≠ 0 →
        iteratedDeriv 2 (nevoPangF (k + 1)) z / nevoPangF (k + 1) z ^ 3 =
          nevoPangFEntireQuot (k + 1) z) ∧
      (∀ k : ℕ, ∀ z ∈ ball (0 : ℂ) 2,
        ‖nevoPangFEntireQuot (k + 1) z‖ ≤ 1 ∧
          ‖iteratedDeriv 2 (nevoPangF (k + 1)) z / nevoPangF (k + 1) z ^ 3‖ ≤ 1) ∧
      ¬ IsQuasiNormalMeromorphicSeqOn (fun k z ↦ (nevoPangF (k + 1) z : OnePoint ℂ))
        (ball (0 : ℂ) 2) :=
  ⟨fun k ↦ nevoPangF_differentiable (k + 1),
    fun k ↦ nevoPangFEntireQuot_differentiable (k + 1),
    fun k _ hz ↦ iteratedDeriv_two_nevoPangF_div_pow_three_eq
      (Nat.succ_le_succ (Nat.zero_le k)) hz,
    fun k _ hz ↦
      ⟨norm_nevoPangFEntireQuot_le_one (Nat.succ_le_succ (Nat.zero_le k))
        (ball_subset_closedBall hz),
       norm_iteratedDeriv_two_nevoPangF_div_pow_three_le_one
        (Nat.succ_le_succ (Nat.zero_le k)) (ball_subset_closedBall hz)⟩,
    not_isQuasiNormalMeromorphicSeqOn_nevoPangF_ball⟩

/-- Stronger quotient counterexample (family form): every `F ∈ nevoPangFamily` is finite and
holomorphic on `ball (0 : ℂ) 2` and its quotient
`(OnePoint.affineChart ∘ F)'' / (OnePoint.affineChart ∘ F)^3` extends across zeros of `F` to a
holomorphic member of `nevoPangQuotFamily`; although `nevoPangQuotFamily` and the pointwise
quotients are locally uniformly bounded (in fact uniformly bounded by `1`) on `ball (0 : ℂ) 2`,
`nevoPangFamily` is not quasi-normal on `ball (0 : ℂ) 2`. -/
theorem nevoPang_remark2_stronger_counterexample_family :
    (∀ F ∈ nevoPangFamily, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F (ball (0 : ℂ) 2) ∧
      ∀ z ∈ ball (0 : ℂ) 2, F z ≠ ∞) ∧
      (∀ F ∈ nevoPangFamily, ∃ q ∈ nevoPangQuotFamily, Differentiable ℂ q ∧
        ∀ z : ℂ, OnePoint.affineChart (F z) ≠ 0 →
          iteratedDeriv 2 (fun w ↦ OnePoint.affineChart (F w)) z /
            OnePoint.affineChart (F z) ^ 3 = q z) ∧
      (∀ K ⊆ ball (0 : ℂ) 2, IsCompact K →
        ∃ M : ℝ, (∀ q ∈ nevoPangQuotFamily, ∀ z ∈ K, ‖q z‖ ≤ M) ∧
          ∀ F ∈ nevoPangFamily, ∀ z ∈ K,
            ‖iteratedDeriv 2 (fun w ↦ OnePoint.affineChart (F w)) z /
              OnePoint.affineChart (F z) ^ 3‖ ≤ M) ∧
      ¬ IsQuasiNormalMeromorphicOn nevoPangFamily (ball (0 : ℂ) 2) := by
  refine ⟨?_, ?_, ?_, not_isQuasiNormalMeromorphicOn_nevoPangFamily_ball⟩
  · intro F hF
    obtain ⟨k, rfl⟩ := mem_nevoPangFamily_iff.mp hF
    exact ⟨mdifferentiableOn_coe_nevoPangF (k + 1) (ball (0 : ℂ) 2),
      fun _ _ ↦ OnePoint.coe_ne_infty _⟩
  · intro F hF
    obtain ⟨k, rfl⟩ := mem_nevoPangFamily_iff.mp hF
    refine ⟨nevoPangFEntireQuot (k + 1), mem_nevoPangQuotFamily_iff.mpr ⟨k, rfl⟩,
      nevoPangFEntireQuot_differentiable (k + 1), fun z hz ↦ ?_⟩
    simpa only [OnePoint.affineChart_coe] using
      iteratedDeriv_two_nevoPangF_div_pow_three_eq (Nat.succ_le_succ (Nat.zero_le k))
        (by simpa only [OnePoint.affineChart_coe] using hz)
  · intro K hKB _
    refine ⟨1, ?_, ?_⟩
    · intro q hq z hzK
      obtain ⟨k, rfl⟩ := mem_nevoPangQuotFamily_iff.mp hq
      exact norm_nevoPangFEntireQuot_le_one (Nat.succ_le_succ (Nat.zero_le k))
        (ball_subset_closedBall (hKB hzK))
    · intro F hF z hzK
      obtain ⟨k, rfl⟩ := mem_nevoPangFamily_iff.mp hF
      simpa only [OnePoint.affineChart_coe] using
        norm_iteratedDeriv_two_nevoPangF_div_pow_three_le_one
          (Nat.succ_le_succ (Nat.zero_le k)) (ball_subset_closedBall (hKB hzK))

/-- Existential form of the stronger quotient counterexample: local uniform boundedness (and even
uniform boundedness by `1`) of the holomorphic quotient family `{f'' / f^3 : f ∈ ℱ}` on
`ball (0 : ℂ) 2` does not imply quasi-normality of `ℱ`. -/
theorem exists_holomorphic_seq_quotient_locallyBounded_not_quasiNormal :
    ∃ (f q : ℕ → ℂ → ℂ),
      (∀ n, Differentiable ℂ (f n)) ∧
      (∀ n, Differentiable ℂ (q n)) ∧
      (∀ n, ∀ z : ℂ, f n z ≠ 0 → iteratedDeriv 2 (f n) z / f n z ^ 3 = q n z) ∧
      (∀ n, ∀ z ∈ ball (0 : ℂ) 2,
        ‖q n z‖ ≤ 1 ∧ ‖iteratedDeriv 2 (f n) z / f n z ^ 3‖ ≤ 1) ∧
      ¬ IsQuasiNormalMeromorphicSeqOn (fun n z ↦ (f n z : OnePoint ℂ)) (ball (0 : ℂ) 2) ∧
      ¬ IsQuasiNormalMeromorphicOn (Set.range fun n z ↦ (f n z : OnePoint ℂ))
        (ball (0 : ℂ) 2) :=
  ⟨fun k ↦ nevoPangF (k + 1), fun k ↦ nevoPangFEntireQuot (k + 1),
    fun k ↦ nevoPangF_differentiable (k + 1),
    fun k ↦ nevoPangFEntireQuot_differentiable (k + 1),
    fun k _ hz ↦ iteratedDeriv_two_nevoPangF_div_pow_three_eq
      (Nat.succ_le_succ (Nat.zero_le k)) hz,
    fun k _ hz ↦
      ⟨norm_nevoPangFEntireQuot_le_one (Nat.succ_le_succ (Nat.zero_le k))
        (ball_subset_closedBall hz),
       norm_iteratedDeriv_two_nevoPangF_div_pow_three_le_one
        (Nat.succ_le_succ (Nat.zero_le k)) (ball_subset_closedBall hz)⟩,
    not_isQuasiNormalMeromorphicSeqOn_nevoPangF_ball,
    by simpa [nevoPangFamily_def] using not_isQuasiNormalMeromorphicOn_nevoPangFamily_ball⟩

end StrongerCounterexample

end Papers.arxiv_1111_0841
