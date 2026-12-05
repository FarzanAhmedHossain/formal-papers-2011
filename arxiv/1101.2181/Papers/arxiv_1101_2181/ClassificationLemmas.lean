module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Le Anh Vu, Ha Van Hieu, Tran Thi Hieu
   Nghia, "Classification of 5-Dimensional MD-Algebras Having Non-Commutative Derived Ideals",
   arXiv:1101.2181 (v1), https://arxiv.org/abs/1101.2181. Original paper copyright (c) 2011 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.DoubleExtension
public import PaperLib.Algebra.Lie.OuterAction
public import Papers.arxiv_1101_2181.MDAlgebra

/-!
# Classification Lemmas and Explicit Canonical MD-Algebra Models

Formalization of the trace-zero and two-dimensional derived-ideal lemmas from Subsection 2.2,
the canonical $5$-dimensional indecomposable $\mathrm{MD}5$-algebra model, and the $4$-dimensional
solvable diamond ($\mathrm{MD}4$) witness (demonstrating sharpness of $n \ge 5$ in Subsection 2.1
and non-vacuity of the decomposable case in Subsection 2.2 via `LieAlgebra.Diamond ℝ` and
`LieAlgebra.AbelianLie ℝ`) from Le Anh Vu, Ha Van Hieu, and Tran Thi Hieu Nghia, *Classification
of 5-Dimensional MD-Algebras Having Non-Commutative Derived Ideals*, `arXiv:1101.2181v1`
(`https://arxiv.org/abs/1101.2181`). All proofs use standard Lean axioms.

## Source correspondence

* `main.tex:353-359` (Lemma 2.2.2): `adOnDerivedOne`, `trace_adOnDerivedOne_eq_zero`.
* `main.tex:361-372` (Lemma 2.2.3): `isLieAbelian_derivedSeries_one_of_finrank_eq_two`.
* `main.tex:336-348`, `main.tex:568-575` (canonical indecomposable $\mathrm{MD}5$-algebra of
  Theorem 2.2.1(ii)): `CanonicalMD5Algebra`, `CanonicalMD5Algebra.lieEquivOfBasis`,
  `CanonicalMD5Algebra.toMatrix_adOnDerivedOne_basis_0`,
  `CanonicalMD5Algebra.toMatrix_adOnDerivedOne_basis_1`, `CanonicalMD5Algebra.isMDnAlgebra`,
  `CanonicalMD5Algebra.isIndecomposable`, `CanonicalMD5Algebra.not_isLieAbelian_derivedSeries_one`.
* `main.tex:335` (decomposable $\mathrm{MD}5$-algebra witness for Theorem 2.2.1(i), on upstream
  `LieAlgebra.Diamond ℝ` and `LieAlgebra.AbelianLie ℝ`): `finrank_diamond_real`,
  `finrank_abelianLie_real`, `not_isLieAbelian_derivedSeries_one_diamond_real`,
  `isMDAlgebra_diamond_real`, `isMDnAlgebra_diamond_real`,
  `isMDnAlgebra_diamond_prod_abelianLie_real`, `isDecomposable_diamond_prod_abelianLie_real`,
  `not_isLieAbelian_derivedSeries_one_diamond_prod_abelianLie_real`.

## Main declarations

* **Lemmas 2.2.2–2.2.3**: `adOnDerivedOne`, `adOnDerivedOne_apply`, `adOnDerivedOne_lie`,
  `trace_adOnDerivedOne_eq_zero`, `isLieAbelian_derivedSeries_one_of_finrank_eq_two`.
* **Canonical $\mathrm{MD}5$-algebra (Theorem 2.2.1(ii))**: `CanonicalMD5Algebra`, `basis`,
  `finrank_eq_five`, `lieEquivOfBasis`, `derivedOneBasis`, `toMatrix_adOnDerivedOne_basis_0`,
  `toMatrix_adOnDerivedOne_basis_1`, `mem_derivedSeries_one_iff`, `derivedSeries_one_eq`,
  `finrank_derivedSeries_one`, `mem_derivedSeries_two_iff`, `derivedSeries_two_eq`,
  `finrank_derivedSeries_two`, `derivedSeries_three_eq_bot`, `not_isLieAbelian_derivedSeries_one`,
  `kirillovRank_eq_zero_or_four`, `isMDAlgebra`, `isMDnAlgebra`, `center_eq_bot`,
  `isIndecomposable`.
* **Diamond $\mathrm{MD}4$-algebra and decomposable $\mathrm{MD}5$ witness**:
  `finrank_diamond_real`, `finrank_abelianLie_real`,
  `not_isLieAbelian_derivedSeries_one_diamond_real`, `isMDAlgebra_diamond_real`,
  `isMDnAlgebra_diamond_real`, `isMDnAlgebra_diamond_prod_abelianLie_real`,
  `isDecomposable_diamond_prod_abelianLie_real`,
  `not_isLieAbelian_derivedSeries_one_diamond_prod_abelianLie_real`.
-/

public section

open scoped Matrix
open Module (Dual Basis finrank)
open TauCeti.Lie

namespace Papers.arxiv_1101_2181

/-! ### Part 1: Trace-Zero Lemma and Two-Dimensional Derived Ideal Commutativity -/

section DerivedAdjointTrace
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- The restriction of the adjoint operator $\mathrm{ad}_Z = [Z, \cdot]$ to the first derived
ideal $L^1 = [L, L]$. -/
def adOnDerivedOne (Z : L) :
    LieAlgebra.derivedSeries ℝ L 1 →ₗ[ℝ] LieAlgebra.derivedSeries ℝ L 1 where
  toFun x := ⟨⁅Z, (x : L)⁆, (LieAlgebra.derivedSeries ℝ L 1).lie_mem x.2⟩
  map_add' x y := Subtype.ext (lie_add Z (x : L) (y : L))
  map_smul' c x := Subtype.ext (lie_smul c Z (x : L))

@[simp] theorem adOnDerivedOne_apply (Z : L) (x : LieAlgebra.derivedSeries ℝ L 1) :
    (adOnDerivedOne Z x : L) = ⁅Z, (x : L)⁆ := by rfl

/-- `adOnDerivedOne` sends Lie brackets to endomorphism commutators. -/
theorem adOnDerivedOne_lie (X Y : L) :
    adOnDerivedOne ⁅X, Y⁆ =
      adOnDerivedOne X * adOnDerivedOne Y - adOnDerivedOne Y * adOnDerivedOne X := by
  ext ⟨z, _⟩; exact lie_lie X Y z

/-- **Trace-zero lemma on the derived ideal**: for every $Z \in L^1 = [L, L]$ in a real Lie algebra
$L$, $\mathrm{Tr}(\mathrm{ad}_Z|_{L^1}) = 0$. -/
theorem trace_adOnDerivedOne_eq_zero {Z : L} (hZ : Z ∈ LieAlgebra.derivedSeries ℝ L 1) :
    LinearMap.trace ℝ (LieAlgebra.derivedSeries ℝ L 1) (adOnDerivedOne Z) = 0 := by
  let adLin : L →ₗ[ℝ] (LieAlgebra.derivedSeries ℝ L 1 →ₗ[ℝ] LieAlgebra.derivedSeries ℝ L 1) :=
    { toFun := adOnDerivedOne
      map_add' X Y := by ext ⟨z, _⟩; exact add_lie X Y z
      map_smul' c X := by ext ⟨z, _⟩; exact smul_lie c X z }
  let φ : L →ₗ[ℝ] ℝ := (LinearMap.trace ℝ (LieAlgebra.derivedSeries ℝ L 1)).comp adLin
  have hle : (LieAlgebra.derivedSeries ℝ L 1 : Submodule ℝ L) ≤ LinearMap.ker φ := by
    rw [LieAlgebra.coe_derivedSeries_one_eq, Submodule.span_le]
    rintro _ ⟨X, Y, rfl⟩
    exact LinearMap.mem_ker.mpr (by
      change LinearMap.trace ℝ (LieAlgebra.derivedSeries ℝ L 1) (adOnDerivedOne ⁅X, Y⁆) = 0
      rw [adOnDerivedOne_lie, map_sub, LinearMap.trace_mul_comm, sub_self])
  exact LinearMap.mem_ker.mp (hle hZ)

/-- **Commutativity of two-dimensional derived ideals**: if a finite-dimensional real Lie algebra
$L$ satisfies $\dim_{\mathbb{R}} L^1 = 2$, then $L^1 = [L, L]$ is abelian. -/
theorem isLieAbelian_derivedSeries_one_of_finrank_eq_two [FiniteDimensional ℝ L]
    (hdim : finrank ℝ (LieAlgebra.derivedSeries ℝ L 1) = 2) :
    IsLieAbelian (LieAlgebra.derivedSeries ℝ L 1) := by
  let G1 := LieAlgebra.derivedSeries ℝ L 1
  let b : Basis (Fin 2) ℝ G1 := (Module.finBasis ℝ G1).reindex (finCongr hdim)
  let X : G1 := b 0; let Y : G1 := b 1
  have hadX0 : adOnDerivedOne (X : L) X = 0 := Subtype.ext (lie_self (X : L))
  have hadX1 : adOnDerivedOne (X : L) Y = ⁅X, Y⁆ := Subtype.ext rfl
  have hadY0 : adOnDerivedOne (Y : L) X = -⁅X, Y⁆ :=
    Subtype.ext (by change ⁅(Y : L), (X : L)⁆ = -⁅(X : L), (Y : L)⁆; rw [← lie_skew])
  have hadY1 : adOnDerivedOne (Y : L) Y = 0 := Subtype.ext (lie_self (Y : L))
  have htrX : LinearMap.trace ℝ G1 (adOnDerivedOne (X : L)) = b.repr ⁅X, Y⁆ 1 := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace, Fin.sum_univ_two]
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, X, Y, hadX0, hadX1, map_zero,
      Finsupp.coe_zero, Pi.zero_apply, zero_add]
  have htrY : LinearMap.trace ℝ G1 (adOnDerivedOne (Y : L)) = -b.repr ⁅X, Y⁆ 0 := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace, Fin.sum_univ_two]
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, X, Y, hadY0, hadY1, map_neg, map_zero,
      Finsupp.coe_neg, Finsupp.coe_zero, Pi.neg_apply, Pi.zero_apply, add_zero]
  have hc1 : b.repr ⁅X, Y⁆ 1 = 0 := htrX.symm.trans (trace_adOnDerivedOne_eq_zero X.2)
  have hc0 : b.repr ⁅X, Y⁆ 0 = 0 :=
    neg_eq_zero.mp (htrY.symm.trans (trace_adOnDerivedOne_eq_zero Y.2))
  have hXY : ⁅X, Y⁆ = 0 := by
    rw [← b.sum_repr ⁅X, Y⁆, Fin.sum_univ_two, hc0, hc1, zero_smul, zero_smul, add_zero]
  have hYX : ⁅Y, X⁆ = 0 := by rw [← lie_skew, hXY, neg_zero]
  refine ⟨fun u v ↦ ?_⟩
  rw [← b.sum_repr u, ← b.sum_repr v, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [X, Y] at hXY hYX
  simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, hXY, hYX, smul_zero, add_zero]

end DerivedAdjointTrace

/-! ### Part 2: Canonical 5-Dimensional Indecomposable MD5-Algebra -/

/-- The canonical $5$-dimensional indecomposable $\mathrm{MD}5$-algebra with non-commutative
derived ideal, realized on $\mathbb{R}^5$ with standard basis $(X_1, \dots, X_5)$ satisfying
$[X_1, X_3] = X_3$, $[X_1, X_4] = X_4$, $[X_1, X_5] = 2 X_5$, $[X_2, X_3] = X_4$,
$[X_2, X_4] = -X_3$, $[X_3, X_4] = X_5$, and all other basis brackets zero. -/
@[ext]
structure CanonicalMD5Algebra where
  /-- Coordinate vector $(x_1, x_2, x_3, x_4, x_5) \in \mathbb{R}^5$. -/
  toFun : Fin 5 → ℝ

namespace CanonicalMD5Algebra

/-- Coordinate bijection `CanonicalMD5Algebra ≃ (Fin 5 → ℝ)`. -/
def toEquiv : CanonicalMD5Algebra ≃ (Fin 5 → ℝ) := ⟨toFun, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance instAddCommGroup : AddCommGroup CanonicalMD5Algebra := toEquiv.addCommGroup
instance instModule : Module ℝ CanonicalMD5Algebra :=
  ({ toEquiv with map_add' := fun _ _ ↦ by rfl : CanonicalMD5Algebra ≃+ (Fin 5 → ℝ) }).module ℝ
instance instBracket : Bracket CanonicalMD5Algebra CanonicalMD5Algebra where
  bracket x y := ⟨fun i ↦ match i with
    | 0 | 1 => 0
    | 2 => (x.toFun 0 * y.toFun 2 - x.toFun 2 * y.toFun 0) -
        (x.toFun 1 * y.toFun 3 - x.toFun 3 * y.toFun 1)
    | 3 => (x.toFun 0 * y.toFun 3 - x.toFun 3 * y.toFun 0) +
        (x.toFun 1 * y.toFun 2 - x.toFun 2 * y.toFun 1)
    | 4 => 2 * (x.toFun 0 * y.toFun 4 - x.toFun 4 * y.toFun 0) +
        (x.toFun 2 * y.toFun 3 - x.toFun 3 * y.toFun 2)⟩

@[simp] theorem zero_toFun (i : Fin 5) : (0 : CanonicalMD5Algebra).toFun i = 0 := by rfl
@[simp] theorem add_toFun (x y : CanonicalMD5Algebra) (i : Fin 5) :
    (x + y).toFun i = x.toFun i + y.toFun i := by rfl
@[simp] theorem neg_toFun (x : CanonicalMD5Algebra) (i) : (-x).toFun i = -x.toFun i := by rfl
@[simp] theorem sub_toFun (x y : CanonicalMD5Algebra) (i : Fin 5) :
    (x - y).toFun i = x.toFun i - y.toFun i := by rfl
@[simp] theorem smul_toFun (c : ℝ) (x : CanonicalMD5Algebra) (i) :
    (c • x).toFun i = c * x.toFun i := by rfl
@[simp] theorem lie_toFun_0 (x y : CanonicalMD5Algebra) : ⁅x, y⁆.toFun 0 = 0 := by rfl
@[simp] theorem lie_toFun_1 (x y : CanonicalMD5Algebra) : ⁅x, y⁆.toFun 1 = 0 := by rfl
@[simp] theorem lie_toFun_2 (x y : CanonicalMD5Algebra) :
    ⁅x, y⁆.toFun 2 = (x.toFun 0 * y.toFun 2 - x.toFun 2 * y.toFun 0) -
      (x.toFun 1 * y.toFun 3 - x.toFun 3 * y.toFun 1) := by rfl
@[simp] theorem lie_toFun_3 (x y : CanonicalMD5Algebra) :
    ⁅x, y⁆.toFun 3 = (x.toFun 0 * y.toFun 3 - x.toFun 3 * y.toFun 0) +
      (x.toFun 1 * y.toFun 2 - x.toFun 2 * y.toFun 1) := by rfl
@[simp] theorem lie_toFun_4 (x y : CanonicalMD5Algebra) :
    ⁅x, y⁆.toFun 4 = 2 * (x.toFun 0 * y.toFun 4 - x.toFun 4 * y.toFun 0) +
      (x.toFun 2 * y.toFun 3 - x.toFun 3 * y.toFun 2) := by rfl

instance instLieRing : LieRing CanonicalMD5Algebra where
  add_lie x y z := by ext i; fin_cases i <;> simp <;> ring
  lie_add x y z := by ext i; fin_cases i <;> simp <;> ring
  lie_self x := by ext i; fin_cases i <;> simp <;> ring
  leibniz_lie x y z := by ext i; fin_cases i <;> simp <;> ring
instance instLieAlgebra : LieAlgebra ℝ CanonicalMD5Algebra where
  lie_smul c x y := by ext i; fin_cases i <;> simp <;> ring

/-- Canonical $\mathbb{R}$-linear coordinate equivalence `CanonicalMD5Algebra ≃ₗ[ℝ] (Fin 5 → ℝ)`. -/
def toPiLinearEquiv : CanonicalMD5Algebra ≃ₗ[ℝ] (Fin 5 → ℝ) :=
  { toEquiv with map_add' := fun _ _ ↦ by rfl, map_smul' := fun _ _ ↦ by rfl }

@[simp] theorem toPiLinearEquiv_apply (x : CanonicalMD5Algebra) :
    toPiLinearEquiv x = x.toFun := by rfl
@[simp] theorem toPiLinearEquiv_symm_apply (v : Fin 5 → ℝ) :
    (toPiLinearEquiv.symm v).toFun = v := by rfl
instance instFiniteDimensional : FiniteDimensional ℝ CanonicalMD5Algebra :=
  Module.Finite.equiv toPiLinearEquiv.symm
instance instNontrivial : Nontrivial CanonicalMD5Algebra :=
  ⟨⟨0, ⟨fun _ ↦ 1⟩, fun h ↦ one_ne_zero (congrFun (congrArg toFun h) 0).symm⟩⟩

/-- Standard basis $(X_1, X_2, X_3, X_4, X_5)$ of `CanonicalMD5Algebra`. -/
noncomputable def basis : Basis (Fin 5) ℝ CanonicalMD5Algebra :=
  (Pi.basisFun ℝ (Fin 5)).map toPiLinearEquiv.symm

@[simp] theorem basis_toFun (i j : Fin 5) : (basis i).toFun j = if j = i then 1 else 0 := by
  simp [basis, Pi.basisFun_apply, Pi.single_apply]
@[simp] theorem basis_repr_apply (x : CanonicalMD5Algebra) (i : Fin 5) :
    basis.repr x i = x.toFun i := by simp [basis]
/-- `CanonicalMD5Algebra` has dimension $5$ over $\mathbb{R}$. -/
theorem finrank_eq_five : finrank ℝ CanonicalMD5Algebra = 5 :=
  toPiLinearEquiv.finrank_eq.trans (by simp)

@[simp] theorem bracket_basis_0_1 : ⁅basis 0, basis 1⁆ = 0 := by ext i; fin_cases i <;> simp
@[simp] theorem bracket_basis_0_2 : ⁅basis 0, basis 2⁆ = basis 2 := by ext i; fin_cases i <;> simp
@[simp] theorem bracket_basis_0_3 : ⁅basis 0, basis 3⁆ = basis 3 := by ext i; fin_cases i <;> simp
@[simp] theorem bracket_basis_0_4 : ⁅basis 0, basis 4⁆ = (2 : ℝ) • basis 4 := by
  ext i; fin_cases i <;> simp
@[simp] theorem bracket_basis_1_2 : ⁅basis 1, basis 2⁆ = basis 3 := by ext i; fin_cases i <;> simp
@[simp] theorem bracket_basis_1_3 : ⁅basis 1, basis 3⁆ = -basis 2 := by ext i; fin_cases i <;> simp
@[simp] theorem bracket_basis_1_4 : ⁅basis 1, basis 4⁆ = 0 := by ext i; fin_cases i <;> simp
@[simp] theorem bracket_basis_2_3 : ⁅basis 2, basis 3⁆ = basis 4 := by ext i; fin_cases i <;> simp
@[simp] theorem bracket_basis_2_4 : ⁅basis 2, basis 4⁆ = 0 := by ext i; fin_cases i <;> simp
@[simp] theorem bracket_basis_3_4 : ⁅basis 3, basis 4⁆ = 0 := by ext i; fin_cases i <;> simp

/-- **Universal recognition isomorphism**: any real Lie algebra admitting a $5$-element basis
satisfying the structure equations of `CanonicalMD5Algebra` is Lie-isomorphic to
`CanonicalMD5Algebra`. -/
noncomputable def lieEquivOfBasis {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (b : Basis (Fin 5) ℝ L)
    (h01 : ⁅b 0, b 1⁆ = 0) (h02 : ⁅b 0, b 2⁆ = b 2) (h03 : ⁅b 0, b 3⁆ = b 3)
    (h04 : ⁅b 0, b 4⁆ = (2 : ℝ) • b 4) (h12 : ⁅b 1, b 2⁆ = b 3) (h13 : ⁅b 1, b 3⁆ = -b 2)
    (h14 : ⁅b 1, b 4⁆ = 0) (h23 : ⁅b 2, b 3⁆ = b 4) (h24 : ⁅b 2, b 4⁆ = 0)
    (h34 : ⁅b 3, b 4⁆ = 0) : L ≃ₗ⁅ℝ⁆ CanonicalMD5Algebra := by
  let e : L ≃ₗ[ℝ] CanonicalMD5Algebra := b.equiv basis (Equiv.refl (Fin 5))
  have he (i : Fin 5) : e (b i) = basis i := by simp [e]
  have hskew {p q : Fin 5} (hpq : e ⁅b p, b q⁆ = ⁅basis p, basis q⁆) :
      e ⁅b q, b p⁆ = ⁅basis q, basis p⁆ := by
    have hb : ⁅b q, b p⁆ = -⁅b p, b q⁆ := by rw [← lie_skew]
    rw [hb, map_neg, hpq, lie_skew]
  have hbasis (i j : Fin 5) : e ⁅b i, b j⁆ = ⁅basis i, basis j⁆ := by
    fin_cases i <;> fin_cases j <;>
      first
      | (simp [h01, h02, h03, h04, h12, h13, h14, h23, h24, h34, he]; done)
      | exact hskew (by simp [h01, h02, h03, h04, h12, h13, h14, h23, h24, h34, he])
  refine { e with map_lie' := fun {x y} ↦ ?_ }
  change e ⁅x, y⁆ = ⁅e x, e y⁆
  conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y]
  conv_rhs => rw [← b.sum_repr x, ← b.sum_repr y]
  simp only [sum_lie, lie_sum, smul_lie, lie_smul, map_sum, map_smul, he, hbasis]

@[simp] theorem lieEquivOfBasis_apply_basis {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (b : Basis (Fin 5) ℝ L)
    (h01 : ⁅b 0, b 1⁆ = 0) (h02 : ⁅b 0, b 2⁆ = b 2) (h03 : ⁅b 0, b 3⁆ = b 3)
    (h04 : ⁅b 0, b 4⁆ = (2 : ℝ) • b 4) (h12 : ⁅b 1, b 2⁆ = b 3) (h13 : ⁅b 1, b 3⁆ = -b 2)
    (h14 : ⁅b 1, b 4⁆ = 0) (h23 : ⁅b 2, b 3⁆ = b 4) (h24 : ⁅b 2, b 4⁆ = 0)
    (h34 : ⁅b 3, b 4⁆ = 0) (i : Fin 5) :
    lieEquivOfBasis b h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 (b i) = basis i := by
  change (b.equiv basis (Equiv.refl (Fin 5))) (b i) = basis i; simp

private theorem eq_lincomb_derivedOne {x : CanonicalMD5Algebra}
    (h0 : x.toFun 0 = 0) (h1 : x.toFun 1 = 0) :
    x = x.toFun 2 • basis 2 + x.toFun 3 • basis 3 + x.toFun 4 • basis 4 := by
  ext i; fin_cases i <;> simp [h0, h1]

/-- Membership characterization of the first derived ideal of `CanonicalMD5Algebra`:
$x \in G^1 \iff x_1 = x_2 = 0$. -/
theorem mem_derivedSeries_one_iff (x : CanonicalMD5Algebra) :
    x ∈ LieAlgebra.derivedSeries ℝ CanonicalMD5Algebra 1 ↔ x.toFun 0 = 0 ∧ x.toFun 1 = 0 := by
  refine ⟨fun hx ↦ ?_, fun ⟨h0, h1⟩ ↦ ?_⟩
  · have hle : (LieAlgebra.derivedSeries ℝ CanonicalMD5Algebra 1 : Submodule ℝ _) ≤
        LinearMap.ker ((LinearMap.proj (0 : Fin 5)).comp toPiLinearEquiv.toLinearMap) ⊓
        LinearMap.ker ((LinearMap.proj (1 : Fin 5)).comp toPiLinearEquiv.toLinearMap) := by
      rw [LieAlgebra.coe_derivedSeries_one_eq, Submodule.span_le]
      rintro _ ⟨u, v, rfl⟩; exact ⟨LinearMap.mem_ker.mpr rfl, LinearMap.mem_ker.mpr rfl⟩
    exact ⟨LinearMap.mem_ker.mp (hle hx).1, LinearMap.mem_ker.mp (hle hx).2⟩
  · rw [eq_lincomb_derivedOne h0 h1]
    exact add_mem (add_mem
      (Submodule.smul_mem _ _ (bracket_basis_0_2 ▸ LieSubmodule.lie_mem_lie trivial trivial))
      (Submodule.smul_mem _ _ (bracket_basis_0_3 ▸ LieSubmodule.lie_mem_lie trivial trivial)))
      (Submodule.smul_mem _ _ (bracket_basis_2_3 ▸ LieSubmodule.lie_mem_lie trivial trivial))

/-- The first derived ideal of `CanonicalMD5Algebra` is spanned by $\{X_3, X_4, X_5\}$. -/
theorem derivedSeries_one_eq :
    (LieAlgebra.derivedSeries ℝ CanonicalMD5Algebra 1 : Submodule ℝ CanonicalMD5Algebra) =
      Submodule.span ℝ {basis 2, basis 3, basis 4} := by
  refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr ?_)
  · obtain ⟨h0, h1⟩ := (mem_derivedSeries_one_iff x).mp hx
    rw [eq_lincomb_derivedOne h0 h1]
    exact Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · rintro y (rfl | rfl | rfl) <;> exact (mem_derivedSeries_one_iff _).mpr ⟨by simp, by simp⟩

/-- Coordinate equivalence between the first derived ideal of `CanonicalMD5Algebra` and
$\mathbb{R}^3$, sending $x \mapsto (x_3, x_4, x_5)$. -/
def derivedOneEquiv :
    LieAlgebra.derivedSeries ℝ CanonicalMD5Algebra 1 ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun x i := match i with | 0 => x.1.toFun 2 | 1 => x.1.toFun 3 | 2 => x.1.toFun 4
  invFun v := ⟨⟨![0, 0, v 0, v 1, v 2]⟩, (mem_derivedSeries_one_iff _).mpr ⟨rfl, rfl⟩⟩
  left_inv x := by
    obtain ⟨h0, h1⟩ := (mem_derivedSeries_one_iff x.1).mp x.2; ext i; fin_cases i <;> simp [h0, h1]
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp

/-- Ordered basis $(X_3, X_4, X_5)$ of the first derived ideal of `CanonicalMD5Algebra`. -/
noncomputable def derivedOneBasis :
    Basis (Fin 3) ℝ (LieAlgebra.derivedSeries ℝ CanonicalMD5Algebra 1) :=
  (Pi.basisFun ℝ (Fin 3)).map derivedOneEquiv.symm

@[simp] theorem derivedOneBasis_0 : (derivedOneBasis 0 : CanonicalMD5Algebra) = basis 2 := by
  ext i; fin_cases i <;> simp [derivedOneBasis, derivedOneEquiv]
@[simp] theorem derivedOneBasis_1 : (derivedOneBasis 1 : CanonicalMD5Algebra) = basis 3 := by
  ext i; fin_cases i <;> simp [derivedOneBasis, derivedOneEquiv]
@[simp] theorem derivedOneBasis_2 : (derivedOneBasis 2 : CanonicalMD5Algebra) = basis 4 := by
  ext i; fin_cases i <;> simp [derivedOneBasis, derivedOneEquiv]
@[simp] theorem derivedOneBasis_repr_0 (x : LieAlgebra.derivedSeries ℝ CanonicalMD5Algebra 1) :
    derivedOneBasis.repr x 0 = x.1.toFun 2 := by simp [derivedOneBasis, derivedOneEquiv]
@[simp] theorem derivedOneBasis_repr_1 (x : LieAlgebra.derivedSeries ℝ CanonicalMD5Algebra 1) :
    derivedOneBasis.repr x 1 = x.1.toFun 3 := by simp [derivedOneBasis, derivedOneEquiv]
@[simp] theorem derivedOneBasis_repr_2 (x : LieAlgebra.derivedSeries ℝ CanonicalMD5Algebra 1) :
    derivedOneBasis.repr x 2 = x.1.toFun 4 := by simp [derivedOneBasis, derivedOneEquiv]

/-- The first derived ideal of `CanonicalMD5Algebra` has dimension $3$. -/
theorem finrank_derivedSeries_one :
    finrank ℝ (LieAlgebra.derivedSeries ℝ CanonicalMD5Algebra 1) = 3 :=
  derivedOneEquiv.finrank_eq.trans (by simp)

/-- Matrix of $\mathrm{ad}_{X_1}|_{G^1}$ in the basis $(X_3, X_4, X_5)$ is
$\mathrm{diag}(1, 1, 2)$. -/
theorem toMatrix_adOnDerivedOne_basis_0 :
    LinearMap.toMatrix derivedOneBasis derivedOneBasis (adOnDerivedOne (basis 0)) =
      Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 2]] := by
  ext i j; fin_cases j <;> fin_cases i <;> simp [LinearMap.toMatrix_apply]

/-- Matrix of $\mathrm{ad}_{X_2}|_{G^1}$ in the basis $(X_3, X_4, X_5)$ is
$\begin{pmatrix} 0 & -1 & 0 \\ 1 & 0 & 0 \\ 0 & 0 & 0 \end{pmatrix}$. -/
theorem toMatrix_adOnDerivedOne_basis_1 :
    LinearMap.toMatrix derivedOneBasis derivedOneBasis (adOnDerivedOne (basis 1)) =
      Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 0]] := by
  ext i j; fin_cases j <;> fin_cases i <;> simp [LinearMap.toMatrix_apply]

/-- Membership characterization of the second derived ideal of `CanonicalMD5Algebra`:
$x \in G^2 \iff x_1 = x_2 = x_3 = x_4 = 0$. -/
theorem mem_derivedSeries_two_iff (x : CanonicalMD5Algebra) :
    x ∈ LieAlgebra.derivedSeries ℝ CanonicalMD5Algebra 2 ↔
      x.toFun 0 = 0 ∧ x.toFun 1 = 0 ∧ x.toFun 2 = 0 ∧ x.toFun 3 = 0 := by
  refine ⟨fun hx ↦ ?_, fun ⟨h0, h1, h2, h3⟩ ↦ ?_⟩
  · let I₂ : LieIdeal ℝ CanonicalMD5Algebra :=
      { carrier := {y | y.toFun 0 = 0 ∧ y.toFun 1 = 0 ∧ y.toFun 2 = 0 ∧ y.toFun 3 = 0}
        add_mem' ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2.1, hb.2.1],
          by simp [ha.2.2.1, hb.2.2.1], by simp [ha.2.2.2, hb.2.2.2]⟩
        zero_mem' := ⟨by simp, by simp, by simp, by simp⟩
        smul_mem' c _ ha := ⟨by simp [ha.1], by simp [ha.2.1], by simp [ha.2.2.1],
          by simp [ha.2.2.2]⟩
        lie_mem {u v} hv := ⟨rfl, rfl, by simp [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2],
          by simp [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2]⟩ }
    have hle : LieAlgebra.derivedSeries ℝ CanonicalMD5Algebra 2 ≤ I₂ := by
      rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
        LieSubmodule.lie_le_iff]
      intro u hu v hv
      obtain ⟨hu0, hu1⟩ := (mem_derivedSeries_one_iff u).mp hu
      obtain ⟨hv0, hv1⟩ := (mem_derivedSeries_one_iff v).mp hv
      exact ⟨rfl, rfl, by simp [hu0, hu1, hv0, hv1], by simp [hu0, hu1, hv0, hv1]⟩
    exact hle hx
  · have hb4 : basis 4 ∈ LieAlgebra.derivedSeries ℝ CanonicalMD5Algebra 2 := by
      rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ]
      exact bracket_basis_2_3 ▸ LieSubmodule.lie_mem_lie
        ((mem_derivedSeries_one_iff _).mpr ⟨by simp, by simp⟩)
        ((mem_derivedSeries_one_iff _).mpr ⟨by simp, by simp⟩)
    rw [show x = x.toFun 4 • basis 4 by ext i; fin_cases i <;> simp [h0, h1, h2, h3]]
    exact Submodule.smul_mem _ _ hb4

/-- The second derived ideal of `CanonicalMD5Algebra` is $\mathbb{R} \cdot X_5$. -/
theorem derivedSeries_two_eq :
    (LieAlgebra.derivedSeries ℝ CanonicalMD5Algebra 2 : Submodule ℝ CanonicalMD5Algebra) =
      ℝ ∙ basis 4 := by
  ext x; change x ∈ LieAlgebra.derivedSeries ℝ CanonicalMD5Algebra 2 ↔ _
  rw [mem_derivedSeries_two_iff, Submodule.mem_span_singleton]
  exact ⟨fun ⟨h0, h1, h2, h3⟩ ↦ ⟨x.toFun 4, by ext i; fin_cases i <;> simp [h0, h1, h2, h3]⟩,
    fun ⟨c, hc⟩ ↦ by subst hc; exact ⟨by simp, by simp, by simp, by simp⟩⟩

/-- The second derived ideal of `CanonicalMD5Algebra` has dimension $1$. -/
theorem finrank_derivedSeries_two :
    finrank ℝ (LieAlgebra.derivedSeries ℝ CanonicalMD5Algebra 2) = 1 := by
  change finrank ℝ
    (LieAlgebra.derivedSeries ℝ CanonicalMD5Algebra 2 : Submodule ℝ CanonicalMD5Algebra) = 1
  rw [derivedSeries_two_eq, finrank_span_singleton (basis.ne_zero 4)]

/-- The third derived ideal of `CanonicalMD5Algebra` is trivial. -/
theorem derivedSeries_three_eq_bot : LieAlgebra.derivedSeries ℝ CanonicalMD5Algebra 3 = ⊥ := by
  rw [eq_bot_iff, LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    LieSubmodule.lie_le_iff]
  intro u hu v hv
  obtain ⟨hu0, hu1, hu2, hu3⟩ := (mem_derivedSeries_two_iff u).mp hu
  obtain ⟨hv0, hv1, hv2, hv3⟩ := (mem_derivedSeries_two_iff v).mp hv
  rw [LieSubmodule.mem_bot]; ext i; fin_cases i <;> simp [hu0, hu1, hu2, hu3, hv0, hv1, hv2, hv3]

instance instIsSolvable : LieAlgebra.IsSolvable CanonicalMD5Algebra :=
  LieAlgebra.IsSolvable.mk derivedSeries_three_eq_bot

/-- The first derived ideal of `CanonicalMD5Algebra` is non-abelian. -/
theorem not_isLieAbelian_derivedSeries_one :
    ¬ IsLieAbelian (LieAlgebra.derivedSeries ℝ CanonicalMD5Algebra 1) := fun hab ↦
  basis.ne_zero 4 (by
    simpa [bracket_basis_2_3] using
      congrArg Subtype.val (trivial_lie_zero _ _ (derivedOneBasis 0) (derivedOneBasis 1)))

/-- Every linear functional on `CanonicalMD5Algebra` has Kirillov rank $0$ or $4$. -/
theorem kirillovRank_eq_zero_or_four (F : Dual ℝ CanonicalMD5Algebra) :
    kirillovRank F = 0 ∨ kirillovRank F = 4 := by
  have hle : kirillovRank F ≤ 5 := finrank_eq_five ▸ kirillovRank_le_finrank F
  obtain ⟨m, hm⟩ := even_kirillovRank F
  by_cases h4 : F (basis 4) ≠ 0
  · right
    have hge := four_le_kirillovRank_of_pfaffian_ne_zero (F := F) (u₀ := basis 0) (u₁ := basis 4)
      (u₂ := basis 2) (u₃ := basis 3) (by
        have h43 : ⁅basis 4, basis 3⁆ = 0 := by rw [← lie_skew, bracket_basis_3_4, neg_zero]
        have h42 : ⁅basis 4, basis 2⁆ = 0 := by rw [← lie_skew, bracket_basis_2_4, neg_zero]
        rw [bracket_basis_0_4, bracket_basis_2_3, h43, h42, map_smul, F.map_zero, smul_eq_mul]
        simp only [mul_zero, sub_zero, add_zero]
        exact mul_ne_zero (mul_ne_zero two_ne_zero h4) h4)
    omega
  · push Not at h4
    by_cases h23 : F (basis 2) ≠ 0 ∨ F (basis 3) ≠ 0
    · right
      have hge := four_le_kirillovRank_of_pfaffian_ne_zero (F := F) (u₀ := basis 0) (u₁ := basis 1)
        (u₂ := basis 2) (u₃ := basis 3) (by
          rw [bracket_basis_0_1, bracket_basis_2_3, bracket_basis_0_2, bracket_basis_1_3,
            bracket_basis_0_3, bracket_basis_1_2, F.map_zero, map_neg]
          have hpos : 0 < F (basis 2) ^ 2 + F (basis 3) ^ 2 := by
            rcases h23 with h2 | h3 <;> positivity
          nlinarith)
      omega
    · push Not at h23; obtain ⟨h2, h3⟩ := h23; left
      rw [kirillovRank_eq_zero_iff_forall_mem_derivedSeries_one]; intro u hu
      obtain ⟨hu0, hu1⟩ := (mem_derivedSeries_one_iff u).mp hu
      rw [eq_lincomb_derivedOne hu0 hu1, map_add, map_add, map_smul, map_smul, map_smul,
        h2, h3, h4]; simp

/-- `CanonicalMD5Algebra` is an MD-algebra. -/
theorem isMDAlgebra : IsMDAlgebra CanonicalMD5Algebra :=
  (isMDAlgebra_def CanonicalMD5Algebra).mpr
    ⟨inferInstance, inferInstance, 4, ⟨2, rfl⟩, by rw [finrank_eq_five]; omega,
      kirillovRank_eq_zero_or_four⟩

/-- `CanonicalMD5Algebra` is an $\mathrm{MD}5$-algebra. -/
theorem isMDnAlgebra : IsMDnAlgebra 5 CanonicalMD5Algebra :=
  (isMDnAlgebra_def 5 CanonicalMD5Algebra).mpr ⟨by omega, finrank_eq_five, isMDAlgebra⟩

/-- `CanonicalMD5Algebra` has trivial center. -/
theorem center_eq_bot : LieAlgebra.center ℝ CanonicalMD5Algebra = ⊥ := by
  rw [eq_bot_iff]; intro x hx; rw [LieModule.mem_maxTrivSubmodule] at hx
  have h0 (i : Fin 5) : ⁅basis 0, x⁆.toFun i = 0 := congrArg (fun z ↦ z.toFun i) (hx (basis 0))
  have h2 (i : Fin 5) : ⁅basis 2, x⁆.toFun i = 0 := congrArg (fun z ↦ z.toFun i) (hx (basis 2))
  have hx2 : x.toFun 2 = 0 := by simpa using h0 2
  have hx3 : x.toFun 3 = 0 := by simpa using h0 3
  have hx4 : x.toFun 4 = 0 := by have := h0 4; simp at this; linarith
  have hx0 : x.toFun 0 = 0 := by have := h2 2; simp at this; linarith
  have hx1 : x.toFun 1 = 0 := by have := h2 3; simp at this; linarith
  rw [LieSubmodule.mem_bot]; ext i; fin_cases i <;> simp [hx0, hx1, hx2, hx3, hx4]

/-- `CanonicalMD5Algebra` is indecomposable. -/
theorem isIndecomposable : IsIndecomposable CanonicalMD5Algebra :=
  isIndecomposable_of_isMDAlgebra_center_eq_bot isMDAlgebra center_eq_bot

end CanonicalMD5Algebra

/-! ### Part 3: Diamond MD4-Algebra and Decomposable MD5 Witness -/

section DiamondWitness
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 200] LieAlgebra.Prod.instLieRing LieAlgebra.Prod.instLieAlgebra

attribute [-instance] TauCeti.LieAlgebra.AffineLine.instLieRing
  TauCeti.LieAlgebra.AffineLine.instLieAlgebra in
private noncomputable def diamondRealLinearEquiv :
    LieAlgebra.Diamond ℝ ≃ₗ[ℝ] Dual ℝ ℝ × (ℝ × ℝ) × ℝ :=
  LieAlgebra.DoubleExtension.toProdLinearEquiv _ _

private instance instFiniteDimensionalDiamondReal :
    FiniteDimensional ℝ (LieAlgebra.Diamond ℝ) :=
  Module.Finite.equiv diamondRealLinearEquiv.symm

private instance instFiniteDimensionalAbelianLieReal :
    FiniteDimensional ℝ (LieAlgebra.AbelianLie ℝ) :=
  Module.Finite.equiv (LieAlgebra.AbelianLie.linearEquiv ℝ ℝ)

private instance instNontrivialDiamondReal : Nontrivial (LieAlgebra.Diamond ℝ) :=
  ⟨⟨0, LieAlgebra.Diamond.centralGen ℝ,
    (LieAlgebra.Diamond.centralGen_ne_zero ℝ).symm⟩⟩

private instance instNontrivialAbelianLieReal : Nontrivial (LieAlgebra.AbelianLie ℝ) :=
  ⟨⟨0, ⟨1⟩, fun h ↦ one_ne_zero (congrArg LieAlgebra.AbelianLie.val h).symm⟩⟩

/-- The canonical $4$-dimensional diamond (oscillator) Lie algebra `LieAlgebra.Diamond ℝ` has
dimension $4$ over $\mathbb{R}$. -/
theorem finrank_diamond_real : finrank ℝ (LieAlgebra.Diamond ℝ) = 4 := by
  rw [diamondRealLinearEquiv.finrank_eq, Module.finrank_prod, Module.finrank_prod,
    Subspace.dual_finrank_eq, Module.finrank_self]
  norm_num

/-- The canonical $1$-dimensional abelian Lie algebra `LieAlgebra.AbelianLie ℝ` has dimension
$1$ over $\mathbb{R}$. -/
theorem finrank_abelianLie_real : finrank ℝ (LieAlgebra.AbelianLie ℝ) = 1 :=
  (LieAlgebra.AbelianLie.linearEquiv ℝ ℝ).symm.finrank_eq.trans (Module.finrank_self ℝ)

attribute [-instance] TauCeti.LieAlgebra.AffineLine.instLieRing
  TauCeti.LieAlgebra.AffineLine.instLieAlgebra in
private lemma exists_noncomm_derivedSeries_one_diamond_real :
    ∃ u v : LieAlgebra.Diamond ℝ,
      u ∈ LieAlgebra.derivedSeries ℝ (LieAlgebra.Diamond ℝ) 1 ∧
      v ∈ LieAlgebra.derivedSeries ℝ (LieAlgebra.Diamond ℝ) 1 ∧
      ⁅u, v⁆ ≠ 0 := by
  let x₀ : LieAlgebra.Diamond ℝ := ⟨0, (0, 0), 1⟩
  let v₁ : LieAlgebra.Diamond ℝ := ⟨0, (1, 0), 0⟩
  let v₂ : LieAlgebra.Diamond ℝ := ⟨0, (0, 1), 0⟩
  have h1 : ⁅x₀, v₁⁆ = v₂ := by
    refine LieAlgebra.DoubleExtension.ext ?_ ?_ ?_
    · refine LinearMap.ext fun k ↦ ?_
      rw [LieAlgebra.DoubleExtension.lie_dual]
      simp [x₀, v₁, v₂, LieAlgebra.DoubleExtension.derivCocycle_apply,
        LieAlgebra.coe_planeDotInvariantForm, LieAlgebra.diamondAction_apply,
        LieDerivation.planeDotForm_apply]
    · rw [LieAlgebra.DoubleExtension.lie_mid]
      ext <;> simp [x₀, v₁, v₂, LieAlgebra.diamondAction_apply, Ring.lie_def]
    · rw [LieAlgebra.DoubleExtension.lie_act]; simp [x₀, v₁, v₂]
  have h2 : ⁅x₀, v₂⁆ = -v₁ := by
    refine LieAlgebra.DoubleExtension.ext ?_ ?_ ?_
    · refine LinearMap.ext fun k ↦ ?_
      rw [LieAlgebra.DoubleExtension.lie_dual, LieAlgebra.DoubleExtension.neg_dual]
      simp [x₀, v₁, v₂, LieAlgebra.DoubleExtension.derivCocycle_apply,
        LieAlgebra.coe_planeDotInvariantForm, LieAlgebra.diamondAction_apply,
        LieDerivation.planeDotForm_apply]
    · rw [LieAlgebra.DoubleExtension.lie_mid, LieAlgebra.DoubleExtension.neg_mid]
      ext <;> simp [x₀, v₁, v₂, LieAlgebra.diamondAction_apply, Ring.lie_def]
    · rw [LieAlgebra.DoubleExtension.lie_act, LieAlgebra.DoubleExtension.neg_act]
      simp [x₀, v₁, v₂]
  have hv₂ : v₂ ∈ LieAlgebra.derivedSeries ℝ (LieAlgebra.Diamond ℝ) 1 :=
    h1 ▸ LieSubmodule.lie_mem_lie trivial trivial
  have hv₁_neg : -v₁ ∈ LieAlgebra.derivedSeries ℝ (LieAlgebra.Diamond ℝ) 1 :=
    h2 ▸ LieSubmodule.lie_mem_lie trivial trivial
  have hne : ⁅v₁, v₂⁆ ≠ 0 := by
    intro h0
    have hd := congrArg (fun w : LieAlgebra.Diamond ℝ ↦ w.dual 1) h0
    rw [LieAlgebra.DoubleExtension.lie_dual, LieAlgebra.DoubleExtension.zero_dual] at hd
    simp [v₁, v₂, LieAlgebra.DoubleExtension.derivCocycle_apply,
      LieAlgebra.coe_planeDotInvariantForm, LieAlgebra.diamondAction_apply,
      LieDerivation.planeDotForm_apply] at hd
  exact ⟨v₁, v₂, neg_mem_iff.mp hv₁_neg, hv₂, hne⟩

/-- The first derived ideal of `LieAlgebra.Diamond ℝ` is non-abelian. -/
theorem not_isLieAbelian_derivedSeries_one_diamond_real :
    ¬ IsLieAbelian (LieAlgebra.derivedSeries ℝ (LieAlgebra.Diamond ℝ) 1) := fun _ ↦ by
  obtain ⟨v₁, v₂, hv₁, hv₂, hne⟩ := exists_noncomm_derivedSeries_one_diamond_real
  let u : LieAlgebra.derivedSeries ℝ (LieAlgebra.Diamond ℝ) 1 := ⟨v₁, hv₁⟩
  let v : LieAlgebra.derivedSeries ℝ (LieAlgebra.Diamond ℝ) 1 := ⟨v₂, hv₂⟩
  exact hne (by simpa [u, v] using congrArg Subtype.val (trivial_lie_zero _ _ u v))

/-- `LieAlgebra.Diamond ℝ` is an MD-algebra (every coadjoint orbit has dimension $0$ or $2$). -/
theorem isMDAlgebra_diamond_real : IsMDAlgebra (LieAlgebra.Diamond ℝ) := by
  refine (isMDAlgebra_def (LieAlgebra.Diamond ℝ)).mpr
    ⟨inferInstance, inferInstance, 2, ⟨1, rfl⟩, by rw [finrank_diamond_real]; omega, fun F ↦ ?_⟩
  have hmem : LieAlgebra.Diamond.centralGen ℝ ∈
      (TauCeti.lieAnnihilator ℝ (LieAlgebra.Diamond ℝ) F).toSubmodule := by
    rw [LieSubalgebra.mem_toSubmodule, TauCeti.mem_lieAnnihilator]; ext w
    have hcw : ⁅LieAlgebra.Diamond.centralGen ℝ, w⁆ = 0 := by
      have hc : ∀ x : LieAlgebra.Diamond ℝ, ⁅x, LieAlgebra.Diamond.centralGen ℝ⁆ = 0 := by
        simpa [LieModule.mem_maxTrivSubmodule] using LieAlgebra.Diamond.centralGen_mem_center ℝ
      have hwc := hc w
      rwa [← lie_skew, neg_eq_zero] at hwc
    rw [Dual.lie_apply, hcw, map_zero, neg_zero, LinearMap.zero_apply]
  have hpos : 1 ≤ finrank ℝ (TauCeti.lieAnnihilator ℝ (LieAlgebra.Diamond ℝ) F) := by
    have h1 : finrank ℝ (ℝ ∙ LieAlgebra.Diamond.centralGen ℝ) = 1 :=
      finrank_span_singleton (LieAlgebra.Diamond.centralGen_ne_zero ℝ)
    have hmono := Submodule.finrank_mono
      ((Submodule.span_singleton_le_iff_mem (LieAlgebra.Diamond.centralGen ℝ) _).mpr hmem)
    change 1 ≤ finrank ℝ (TauCeti.lieAnnihilator ℝ (LieAlgebra.Diamond ℝ) F).toSubmodule; omega
  have hrank := kirillovRank_eq_finrank_sub_lieAnnihilator F
  rw [finrank_diamond_real] at hrank; obtain ⟨m, hm⟩ := even_kirillovRank F; omega

/-- `LieAlgebra.Diamond ℝ` is an $\mathrm{MD}4$-algebra. -/
theorem isMDnAlgebra_diamond_real : IsMDnAlgebra 4 (LieAlgebra.Diamond ℝ) :=
  (isMDnAlgebra_def 4 (LieAlgebra.Diamond ℝ)).mpr
    ⟨by omega, finrank_diamond_real, isMDAlgebra_diamond_real⟩

/-- The direct product `LieAlgebra.Diamond ℝ × LieAlgebra.AbelianLie ℝ` is a $5$-dimensional
$\mathrm{MD}5$-algebra. -/
theorem isMDnAlgebra_diamond_prod_abelianLie_real :
    IsMDnAlgebra 5 (LieAlgebra.Diamond ℝ × LieAlgebra.AbelianLie ℝ) := by
  refine (isMDnAlgebra_def 5 _).mpr
    ⟨by omega, ?_, isMDAlgebra_diamond_real.prod_of_isLieAbelian_right⟩
  rw [Module.finrank_prod, finrank_diamond_real, finrank_abelianLie_real]

/-- The direct product `LieAlgebra.Diamond ℝ × LieAlgebra.AbelianLie ℝ` is decomposable. -/
theorem isDecomposable_diamond_prod_abelianLie_real :
    IsDecomposable (LieAlgebra.Diamond ℝ × LieAlgebra.AbelianLie ℝ) :=
  isDecomposable_of_lieEquiv_prod
    (LieEquiv.refl : (LieAlgebra.Diamond ℝ × LieAlgebra.AbelianLie ℝ) ≃ₗ⁅ℝ⁆
      (LieAlgebra.Diamond ℝ × LieAlgebra.AbelianLie ℝ))

/-- The first derived ideal of `LieAlgebra.Diamond ℝ × LieAlgebra.AbelianLie ℝ` is
non-abelian. -/
theorem not_isLieAbelian_derivedSeries_one_diamond_prod_abelianLie_real :
    ¬ IsLieAbelian
      (LieAlgebra.derivedSeries ℝ (LieAlgebra.Diamond ℝ × LieAlgebra.AbelianLie ℝ) 1) := by
  intro hab
  obtain ⟨v₁, v₂, hv₁, hv₂, hne⟩ := exists_noncomm_derivedSeries_one_diamond_real
  let f := LieHom.inl ℝ (LieAlgebra.Diamond ℝ) (LieAlgebra.AbelianLie ℝ)
  have hu : f v₁ ∈
      LieAlgebra.derivedSeries ℝ (LieAlgebra.Diamond ℝ × LieAlgebra.AbelianLie ℝ) 1 :=
    LieIdeal.derivedSeries_map_le (f := f) 1 (LieIdeal.mem_map hv₁)
  have hv : f v₂ ∈
      LieAlgebra.derivedSeries ℝ (LieAlgebra.Diamond ℝ × LieAlgebra.AbelianLie ℝ) 1 :=
    LieIdeal.derivedSeries_map_le (f := f) 1 (LieIdeal.mem_map hv₂)
  let u' :
      LieAlgebra.derivedSeries ℝ (LieAlgebra.Diamond ℝ × LieAlgebra.AbelianLie ℝ) 1 := ⟨_, hu⟩
  let v' :
      LieAlgebra.derivedSeries ℝ (LieAlgebra.Diamond ℝ × LieAlgebra.AbelianLie ℝ) 1 := ⟨_, hv⟩
  have hfst := congrArg (fun p : LieAlgebra.Diamond ℝ × LieAlgebra.AbelianLie ℝ ↦ p.1)
    (congrArg Subtype.val (trivial_lie_zero _ _ u' v'))
  exact hne (by simpa [u', v', f] using hfst)

end DiamondWitness

end Papers.arxiv_1101_2181
