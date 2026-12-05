module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Eliáš, Jiří Matoušek, "Higher-order
   Erdős–Szekeres theorems", arXiv:1111.3824 (v2), https://arxiv.org/abs/1111.3824. Original
   paper copyright (c) 2011–2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1111_3824.Defs
public import PaperLib.Geometry.Euclidean.OrderType.Defs
public import PaperLib.Geometry.HyperplaneArrangement.AffineArrangement
public import PaperLib.Combinatorics.Ramsey.HypergraphRamsey

import PaperLib.Order.Monotone.ErdosSzekeres
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Order-Type Ramsey Numbers, Vandermonde Lift, and One-Sided Hyperplanes

Section 1 (lines 494–581) and Section 5 (lines 1231–1342) definitions and
Vandermonde constructions from Marek Eliáš and Jiří Matoušek, *Higher-order Erdős–Szekeres
theorems* (`arXiv:1111.3824v2`):

1. **Ordered-sequence order-type Ramsey number $\mathrm{OT}_d(n)$**:
   `HasOrderTypeHomogeneousSubseq`, `exists_hasOrderTypeHomogeneousSubseq`, `seqOrderTypeNumber`,
   `seqOrderTypeNumber_le_hypergraphRamsey₂`, and `seqOrderTypeNumber_one`.
2. **Vandermonde lift and Lemma 5.1**:
   `tildePoint`, `orientationMatrix_tildePoint`, `orientationDet_tildePoint`,
   `realSign_orientationDet_tildePoint`, and `inGeneralPosition_tildePoint`.
3. **One-sided hyperplane arrangements $\mathrm{OSH}_d(n)$ and Vandermonde hyperplanes**:
   `HyperplanesInGeneralPosition`, `arrangementVertices`, `IsOneSidedArrangement`,
   `HasOneSidedSubarrangement`, `exists_hasOneSidedSubarrangement`, `oneSidedHyperplaneNumber`,
   `oneSidedHyperplaneNumber_le_hypergraphRamsey₂`, `vandermondeHyperplane`,
   `vandermondeHyperplane_injective`, `vandermondeHyperplane_comp_injective`,
   `vandermondeHyperplane_unique_inter`, `hyperplanesInGeneralPosition_vandermonde`, and
   `mem_arrangementVertices_vandermonde_last`.
-/

public section

namespace Papers.arxiv_1111_3824

open Finset Polynomial PaperLib

/-! ### 1. Ordered-Sequence Order-Type Ramsey Number $\mathrm{OT}_d(n)$ -/

section OrderTypeRamsey

private lemma orderEmbOfFin_map_univ {k N : ℕ} (f : Fin k ↪o Fin N) :
    (Finset.univ.map f.toEmbedding).orderEmbOfFin (by simp) = f := by
  refine RelEmbedding.ext fun i ↦ congrFun (Finset.orderEmbOfFin_unique
    (s := Finset.univ.map f.toEmbedding) (h := by simp) (f := f)
    (fun j ↦ Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩) f.strictMono).symm i

private def pairOrderEmb {n : ℕ} {u v : Fin n} (huv : u < v) : Fin 2 ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun i : Fin 2 ↦ if i = 0 then u else v) fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all

private lemma inGeneralPosition_fin_one_of_injective {N : ℕ}
    {p : Fin N → EuclideanSpace ℝ (Fin 1)} (hp : Function.Injective (fun i ↦ p i 0)) :
    EuclideanSpace.InGeneralPosition p := by
  by_cases hN : 2 ≤ N
  · refine (EuclideanSpace.inGeneralPosition_iff_orientationDet_ne_zero hN).mpr fun f ↦ ?_
    rw [EuclideanSpace.orientationDet_fin_one]
    exact sub_ne_zero.mpr (hp.ne (f.strictMono (by decide : (0 : Fin 2) < 1)).ne')
  · refine EuclideanSpace.inGeneralPosition_iff.mpr fun s _ ↦ ?_
    have : Subsingleton s := ⟨fun a b ↦ Subtype.ext (Fin.ext (by omega))⟩
    exact affineIndependent_of_subsingleton ℝ (fun i : s ↦ p i.1)

private noncomputable def lexRealEmbed (m : ℕ) (z : Fin m ×ₗ (Fin m)ᵒᵈ) : ℝ :=
  ((ofLex z).1.val : ℝ) * (m : ℝ) - ((OrderDual.ofDual (ofLex z).2).val : ℝ)

private lemma strictMono_lexRealEmbed (m : ℕ) : StrictMono (lexRealEmbed m) := by
  intro z₁ z₂ hz
  rcases Prod.Lex.lt_iff.mp hz with h1 | ⟨h1, h2⟩
  · have ha : ((ofLex z₁).1.val : ℝ) + 1 ≤ ((ofLex z₂).1.val : ℝ) := by exact_mod_cast h1
    have hb₁ : (0 : ℝ) ≤ ((OrderDual.ofDual (ofLex z₁).2).val : ℝ) := Nat.cast_nonneg _
    have hb₂ : ((OrderDual.ofDual (ofLex z₂).2).val : ℝ) < (m : ℝ) := by
      exact_mod_cast (OrderDual.ofDual (ofLex z₂).2).isLt
    have := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg m)
    dsimp only [lexRealEmbed]; linarith
  · have : ((OrderDual.ofDual (ofLex z₂).2).val : ℝ) <
        ((OrderDual.ofDual (ofLex z₁).2).val : ℝ) := by exact_mod_cast h2
    dsimp only [lexRealEmbed]; rw [h1]; linarith

/-- Every $N$-point sequence in general position in $\mathbb{R}^d$ contains an $n$-point
order-type homogeneous subsequence. -/
def HasOrderTypeHomogeneousSubseq (d n N : ℕ) : Prop :=
  ∀ p : Fin N → EuclideanSpace ℝ (Fin d), EuclideanSpace.InGeneralPosition p →
    ∃ g : Fin n ↪o Fin N, EuclideanSpace.IsOrderTypeHomogeneous (p ∘ g)

/-- Definitional characterization of `HasOrderTypeHomogeneousSubseq`. -/
lemma hasOrderTypeHomogeneousSubseq_def (d n N : ℕ) :
    HasOrderTypeHomogeneousSubseq d n N =
      (∀ p : Fin N → EuclideanSpace ℝ (Fin d), EuclideanSpace.InGeneralPosition p →
        ∃ g : Fin n ↪o Fin N, EuclideanSpace.IsOrderTypeHomogeneous (p ∘ g)) := by rfl

/-- Characterization of `HasOrderTypeHomogeneousSubseq`. -/
@[simp]
lemma hasOrderTypeHomogeneousSubseq_iff {d n N : ℕ} :
    HasOrderTypeHomogeneousSubseq d n N ↔
      ∀ p : Fin N → EuclideanSpace ℝ (Fin d), EuclideanSpace.InGeneralPosition p →
        ∃ g : Fin n ↪o Fin N, EuclideanSpace.IsOrderTypeHomogeneous (p ∘ g) := by rfl

/-- Upward monotonicity of `HasOrderTypeHomogeneousSubseq` in the ambient length `N`. -/
theorem HasOrderTypeHomogeneousSubseq.of_le {d n N M : ℕ}
    (h : HasOrderTypeHomogeneousSubseq d n N) (hNM : N ≤ M) :
    HasOrderTypeHomogeneousSubseq d n M := by
  intro p hp
  let ι : Fin N ↪o Fin M := Fin.castLEOrderEmb hNM
  obtain ⟨g, hg⟩ := h (p ∘ ι) (hp.comp_injective ι.injective)
  exact ⟨g.trans ι, hg⟩

private lemma hasOrderTypeHomogeneousSubseq_hypergraphRamsey₂ (d n : ℕ) :
    HasOrderTypeHomogeneousSubseq d n (Finset.hypergraphRamsey₂ (d + 1) n n) := by
  classical
  intro p hp
  let N := Finset.hypergraphRamsey₂ (d + 1) n n
  let c : {e : Finset (Fin N) // e.card = d + 1} → Fin 2 := fun e ↦
    if 0 < EuclideanSpace.orientationDet (p ∘ e.1.orderEmbOfFin e.2) then 0 else 1
  have hmem : ∀ (U : Finset (Fin N)) (hU : U.card = n) (f : Fin (d + 1) ↪o Fin n),
      Finset.univ.map (f.trans (U.orderEmbOfFin hU)).toEmbedding ⊆ U := fun U hU f x hx ↦ by
    rcases Finset.mem_map.mp hx with ⟨i, -, rfl⟩; exact Finset.orderEmbOfFin_mem U hU (f i)
  rcases Finset.isHypergraphRamsey₂_iff.mp
      (Finset.isHypergraphRamsey₂_hypergraphRamsey₂ (d + 1) n n) c with
    ⟨S, hScard, hSmono⟩ | ⟨T, hTcard, hTmono⟩
  · refine ⟨S.orderEmbOfFin hScard, Or.inl fun f ↦ ?_⟩
    let fg := f.trans (S.orderEmbOfFin hScard)
    have hc0 := Finset.isUniformMono_iff.mp hSmono _ (by simp) (hmem S hScard f)
    by_contra hnot
    have hc1 : c ⟨Finset.univ.map fg.toEmbedding, by simp⟩ = 1 := by
      dsimp only [c]; rw [orderEmbOfFin_map_univ fg]; exact ite_eq_right hnot
    exact absurd (hc0.symm.trans hc1) (by decide)
  · refine ⟨T.orderEmbOfFin hTcard, Or.inr fun f ↦ ?_⟩
    let fg := f.trans (T.orderEmbOfFin hTcard)
    have hc1 := Finset.isUniformMono_iff.mp hTmono _ (by simp) (hmem T hTcard f)
    have hnot : ¬ (0 < EuclideanSpace.orientationDet (p ∘ fg)) := fun hpos ↦ by
      have hc0 : c ⟨Finset.univ.map fg.toEmbedding, by simp⟩ = 0 := by
        dsimp only [c]; rw [orderEmbOfFin_map_univ fg]; exact ite_eq_left hpos
      exact absurd (hc0.symm.trans hc1) (by decide)
    exact lt_of_le_of_ne (not_lt.mp hnot) (hp.orientationDet_ne_zero fg)

/-- Existence of a finite Ramsey threshold for order-type homogeneous subsequences. -/
theorem exists_hasOrderTypeHomogeneousSubseq (d n : ℕ) :
    ∃ N, HasOrderTypeHomogeneousSubseq d n N :=
  ⟨Finset.hypergraphRamsey₂ (d + 1) n n, hasOrderTypeHomogeneousSubseq_hypergraphRamsey₂ d n⟩

/-- The ordered-sequence order-type Ramsey number $\mathrm{OT}_d(n)$. -/
noncomputable def seqOrderTypeNumber (d n : ℕ) : ℕ :=
  sInf {N : ℕ | HasOrderTypeHomogeneousSubseq d n N}

/-- Definitional characterization of `seqOrderTypeNumber`. -/
lemma seqOrderTypeNumber_def (d n : ℕ) :
    seqOrderTypeNumber d n = sInf {N : ℕ | HasOrderTypeHomogeneousSubseq d n N} := by rfl

/-- Attainment of `HasOrderTypeHomogeneousSubseq` at `seqOrderTypeNumber d n`. -/
theorem hasOrderTypeHomogeneousSubseq_seqOrderTypeNumber (d n : ℕ) :
    HasOrderTypeHomogeneousSubseq d n (seqOrderTypeNumber d n) := by
  rw [seqOrderTypeNumber_def]
  exact Nat.sInf_mem (s := {N : ℕ | HasOrderTypeHomogeneousSubseq d n N})
    (exists_hasOrderTypeHomogeneousSubseq d n)

/-- Threshold characterization of `seqOrderTypeNumber`. -/
@[simp]
theorem seqOrderTypeNumber_le_iff {d n N : ℕ} :
    seqOrderTypeNumber d n ≤ N ↔ HasOrderTypeHomogeneousSubseq d n N :=
  ⟨fun hle ↦ (hasOrderTypeHomogeneousSubseq_seqOrderTypeNumber d n).of_le hle,
    fun h ↦ Nat.sInf_le h⟩

/-- The hypergraph Ramsey upper bound $\mathrm{OT}_d(n) \le R_{d+1}(n, n)$. -/
theorem seqOrderTypeNumber_le_hypergraphRamsey₂ (d n : ℕ) :
    seqOrderTypeNumber d n ≤ Finset.hypergraphRamsey₂ (d + 1) n n :=
  seqOrderTypeNumber_le_iff.mpr (hasOrderTypeHomogeneousSubseq_hypergraphRamsey₂ d n)

/-- Exact one-dimensional evaluation $\mathrm{OT}_1(n) = (n - 1)^2 + 1$ for $n \ge 1$. -/
theorem seqOrderTypeNumber_one {n : ℕ} (hn : 1 ≤ n) :
    seqOrderTypeNumber 1 n = (n - 1) ^ 2 + 1 := by
  apply le_antisymm
  · refine seqOrderTypeNumber_le_iff.mpr fun p hp ↦ ?_
    have hne_lt : ∀ {a b : Fin ((n - 1) ^ 2 + 1)}, a < b → p a 0 ≠ p b 0 := fun hab h ↦ by
      have hdet := hp.orientationDet_ne_zero (pairOrderEmb hab)
      rw [EuclideanSpace.orientationDet_fin_one] at hdet; exact hdet (sub_eq_zero.mpr h.symm)
    have hinj : Function.Injective (fun i ↦ p i 0) := fun i j hij ↦ by
      rcases lt_trichotomy i j with h | rfl | h
      exacts [absurd hij (hne_lt h), rfl, absurd hij.symm (hne_lt h)]
    rcases exists_strictMono_or_strictAnti_sq_of_injective n hinj with ⟨g, hg⟩ | ⟨h, hh⟩
    · exact ⟨g, Or.inl fun f ↦ by
        rw [EuclideanSpace.orientationDet_fin_one]
        exact sub_pos.mpr (hg (f.strictMono (by decide : (0 : Fin 2) < 1)))⟩
    · exact ⟨h, Or.inr fun f ↦ by
        rw [EuclideanSpace.orientationDet_fin_one]
        exact sub_neg.mpr (hh (f.strictMono (by decide : (0 : Fin 2) < 1)))⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Nat.add_sub_cancel]; by_contra hlt
    have hram : HasOrderTypeHomogeneousSubseq 1 (m + 1) (m * m) := by
      rw [← sq]; exact seqOrderTypeNumber_le_iff.mp (by omega)
    let p : Fin (m * m) → EuclideanSpace ℝ (Fin 1) :=
      fun k ↦ WithLp.toLp 2 fun _ ↦ lexRealEmbed m (erdosSzekeresExtremalSeq m m k)
    have hp : EuclideanSpace.InGeneralPosition p := inGeneralPosition_fin_one_of_injective
      ((strictMono_lexRealEmbed m).injective.comp (injective_erdosSzekeresExtremalSeq m m))
    obtain ⟨g, hpos | hneg⟩ := hram p hp
    · refine not_exists_monotone_erdosSzekeresExtremalSeq m m ⟨g, fun u v huv ↦ ?_⟩
      rcases eq_or_lt_of_le huv with rfl | hlt'; · exact le_rfl
      have hdet := hpos (pairOrderEmb hlt'); rw [EuclideanSpace.orientationDet_fin_one] at hdet
      exact ((strictMono_lexRealEmbed m).lt_iff_lt.mp (sub_pos.mp hdet)).le
    · refine not_exists_antitone_erdosSzekeresExtremalSeq m m ⟨g, fun u v huv ↦ ?_⟩
      rcases eq_or_lt_of_le huv with rfl | hlt'; · exact le_rfl
      have hdet := hneg (pairOrderEmb hlt'); rw [EuclideanSpace.orientationDet_fin_one] at hdet
      exact ((strictMono_lexRealEmbed m).lt_iff_lt.mp (sub_neg.mp hdet)).le

end OrderTypeRamsey

/-! ### 2. Vandermonde Lift and Determinant Identity (Lemma 5.1) -/

section VandermondeLift

private lemma lagrange_interpolate_eval_sum {m : ℕ} {p : Fin (m + 1) → ℝ × ℝ}
    (hx : Function.Injective (fun i ↦ (p i).1)) (i : Fin (m + 1)) :
    ∑ k : Fin (m + 1),
      (Lagrange.interpolate Finset.univ (fun j ↦ (p j).1) (fun j ↦ (p j).2)).coeff k.val *
        (p i).1 ^ k.val = (p i).2 := by
  let L := Lagrange.interpolate Finset.univ (fun j ↦ (p j).1) (fun j ↦ (p j).2)
  have hdeg : L.natDegree < m + 1 := by
    have hlt := Lagrange.degree_interpolate_lt (s := (Finset.univ : Finset (Fin (m + 1))))
      (fun j ↦ (p j).2) hx.injOn
    rw [Finset.card_univ, Fintype.card_fin] at hlt
    rcases eq_or_ne L 0 with h0 | h0
    · simp [h0]
    · rw [Polynomial.degree_eq_natDegree h0] at hlt; exact WithBot.coe_lt_coe.mp hlt
  have heval := Lagrange.eval_interpolate_at_node (fun j ↦ (p j).2) hx.injOn (Finset.mem_univ i)
  rw [← heval, Polynomial.eval_eq_sum_range' hdeg, ← Fin.sum_univ_eq_sum_range]

/-- The Vandermonde lift $\tilde{p} = (x, x^2, \dots, x^{d-1}, y) \in \mathbb{R}^d$ of a planar
point $p = (x, y) \in \mathbb{R}^2$. -/
noncomputable def tildePoint (d : ℕ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j : Fin d ↦ if j.val + 1 < d then p.1 ^ (j.val + 1) else p.2

/-- Evaluation of `tildePoint d p` on every coordinate strictly before the last. -/
@[simp]
lemma tildePoint_apply_lt {d : ℕ} (p : ℝ × ℝ) {j : Fin d} (hj : j.val + 1 < d) :
    tildePoint d p j = p.1 ^ (j.val + 1) := by simp [tildePoint, hj]

/-- Evaluation of `tildePoint d p` on the last coordinate for `d ≥ 1`. -/
@[simp]
lemma tildePoint_apply_last {d : ℕ} (hd : 1 ≤ d) (p : ℝ × ℝ) :
    tildePoint d p ⟨d - 1, by omega⟩ = p.2 := by
  have h : ¬ ((d - 1) + 1 < d) := by omega
  simp [tildePoint, h]

/-- The orientation matrix of `tildePoint d ∘ p` is the Vandermonde matrix of the $x$-coordinates
with its last column replaced by the $y$-coordinates. -/
theorem orientationMatrix_tildePoint {d : ℕ} (hd : 1 ≤ d) (p : Fin (d + 1) → ℝ × ℝ) :
    EuclideanSpace.orientationMatrix (tildePoint d ∘ p) =
      (Matrix.vandermonde (fun i ↦ (p i).1)).updateCol (Fin.last d) (fun i ↦ (p i).2) := by
  ext i j
  refine Fin.cases ?_ (fun k ↦ ?_) j
  · have hne : (0 : Fin (d + 1)) ≠ Fin.last d := Fin.ne_of_val_ne (by simp; omega)
    rw [EuclideanSpace.orientationMatrix_apply_zero, Matrix.updateCol_ne hne,
      Matrix.vandermonde_apply, Fin.val_zero, pow_zero]
  · by_cases hk : k.val + 1 < d
    · have hne : k.succ ≠ Fin.last d := Fin.ne_of_val_ne (by simp; omega)
      rw [EuclideanSpace.orientationMatrix_apply_succ, Function.comp_apply,
        tildePoint_apply_lt _ hk, Matrix.updateCol_ne hne, Matrix.vandermonde_apply, Fin.val_succ]
    · have hk_eq : k = ⟨d - 1, by omega⟩ := Fin.ext (by have := k.isLt; dsimp; omega)
      have hlast : k.succ = Fin.last d := Fin.ext (by have := k.isLt; simp; omega)
      rw [EuclideanSpace.orientationMatrix_apply_succ, Function.comp_apply, hk_eq,
        tildePoint_apply_last hd, ← hk_eq, hlast, Matrix.updateCol_self]

/-- Cramer/Vandermonde determinant identity: for $d \ge 1$ and pairwise distinct $x$-coordinates,
`orientationDet (tildePoint d ∘ p) = (Matrix.vandermonde x).det * pointDividedDiff p`. -/
theorem orientationDet_tildePoint {d : ℕ} (hd : 1 ≤ d) {p : Fin (d + 1) → ℝ × ℝ}
    (hx : Function.Injective (fun i ↦ (p i).1)) :
    EuclideanSpace.orientationDet (tildePoint d ∘ p) =
      (Matrix.vandermonde (fun i ↦ (p i).1)).det * pointDividedDiff p := by
  let L := Lagrange.interpolate Finset.univ (fun i ↦ (p i).1) (fun i ↦ (p i).2)
  have hy : (fun i ↦ (p i).2) =
      fun i ↦ ∑ k : Fin (d + 1), (L.coeff k.val) • Matrix.vandermonde (fun j ↦ (p j).1) i k := by
    ext i
    simpa only [Matrix.vandermonde_apply, smul_eq_mul] using
      (lagrange_interpolate_eval_sum hx i).symm
  rw [EuclideanSpace.orientationDet_def, orientationMatrix_tildePoint hd, hy,
    Matrix.det_updateCol_sum, smul_eq_mul, mul_comm]
  exact congrArg _ (pointDividedDiff_eq_coeff_interpolate hx).symm

/-- Lemma 5.1: for $d \ge 1$ and strictly increasing $x$-coordinates, the
orientation sign of `tildePoint d ∘ p` equals the sign of `pointDividedDiff p`. -/
theorem realSign_orientationDet_tildePoint {d : ℕ} (hd : 1 ≤ d) {p : Fin (d + 1) → ℝ × ℝ}
    (hx : StrictMono (fun i ↦ (p i).1)) :
    realSign (EuclideanSpace.orientationDet (tildePoint d ∘ p)) =
      realSign (pointDividedDiff p) := by
  rw [orientationDet_tildePoint hd hx.injective]
  have hpos : 0 < (Matrix.vandermonde (fun i ↦ (p i).1)).det := by
    rw [Matrix.det_vandermonde]
    exact Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦
      sub_pos.mpr (hx (Finset.mem_Ioi.mp hj))
  exact realSign_mul_of_pos_left hpos (pointDividedDiff p)

/-- The Vandermonde lift maps any planar sequence with injective $x$-coordinates in $d$-general
position ($d \ge 1$) to a point sequence in affine general position in $\mathbb{R}^d$. -/
theorem inGeneralPosition_tildePoint {d N : ℕ} (hd : 1 ≤ d) {p : Fin N → ℝ × ℝ}
    (hx : Function.Injective (fun i ↦ (p i).1)) (hp : IsKGeneralPosition d p) :
    EuclideanSpace.InGeneralPosition (tildePoint d ∘ p) := by
  refine EuclideanSpace.inGeneralPosition_iff.mpr fun s hs ↦ ?_
  rcases Nat.lt_or_eq_of_le hs with hlt | heq
  · have hle : Fintype.card s ≤ (d - 1) + 1 := by rw [Fintype.card_coe]; omega
    let π : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin (d - 1)) :=
      { toFun := fun v ↦ WithLp.toLp 2 fun j : Fin (d - 1) ↦ v ⟨j.val, by omega⟩
        map_add' := fun _ _ ↦ by ext; rfl
        map_smul' := fun _ _ ↦ by ext; rfl }
    have hcomp : π.toAffineMap ∘ (fun i : s ↦ (tildePoint d ∘ p) i.1) =
        fun i : s ↦ EuclideanSpace.momentCurve (d - 1) (p i.1).1 := by
      ext i j
      exact tildePoint_apply_lt (p i.1) (j := ⟨j.val, by omega⟩) (by dsimp; omega)
    exact AffineIndependent.of_comp (f := π.toAffineMap) (by
      rw [hcomp]
      exact EuclideanSpace.affineIndependent_momentCurve_of_card_le hle
        (hx.comp Subtype.val_injective))
  · let f : Fin (d + 1) ↪o Fin N := s.orderEmbOfFin heq
    have hdet : EuclideanSpace.orientationDet ((tildePoint d ∘ p) ∘ f) ≠ 0 := by
      change EuclideanSpace.orientationDet (tildePoint d ∘ (p ∘ f)) ≠ 0
      rw [orientationDet_tildePoint (p := p ∘ f) hd (hx.comp f.injective)]
      exact mul_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr (hx.comp f.injective))
        ((isKGeneralPosition_iff_pointDividedDiff_ne_zero hx).mp hp f)
    let iso : Fin (d + 1) ≃o s := s.orderIsoOfFin heq
    have hcomp : ((tildePoint d ∘ p) ∘ f) ∘ iso.symm.toEmbedding =
        fun i : s ↦ (tildePoint d ∘ p) i.1 := by
      ext i k; change tildePoint d (p (iso (iso.symm i)).1) k = tildePoint d (p i.1) k; simp
    simpa only [hcomp] using
      (EuclideanSpace.orientationDet_ne_zero_iff_affineIndependent.mp hdet).comp_embedding
        iso.symm.toEmbedding

end VandermondeLift

/-! ### 3. One-Sided Hyperplane Arrangements $\mathrm{OSH}_d(n)$ -/

section OneSidedHyperplanes

private lemma exists_preimage_map {α β : Type*} (emb : α ↪ β) {U : Finset α} {T : Finset β}
    (hTU : T ⊆ U.map emb) : ∃ s : Finset α, s ⊆ U ∧ s.card = T.card ∧ s.map emb = T := by
  classical
  let s : Finset α := U.filter (fun a ↦ emb a ∈ T)
  have hsmap : s.map emb = T := by
    ext b; simp only [s, Finset.mem_map, Finset.mem_filter]
    refine ⟨fun ⟨_, ⟨_, hb⟩, heq⟩ ↦ heq ▸ hb, fun hb ↦ ?_⟩
    obtain ⟨a, haU, rfl⟩ := Finset.mem_map.mp (hTU hb)
    exact ⟨a, ⟨haU, hb⟩, rfl⟩
  exact ⟨s, Finset.filter_subset _ U, by rw [← Finset.card_map emb, hsmap], hsmap⟩

/-- A finite collection of affine hyperplanes in $\mathbb{R}^d$ in general position: every
$d$-element subcollection intersects in a unique point. -/
def HyperplanesInGeneralPosition (d : ℕ)
    (H : Finset (HyperplaneArrangement.AffineHyperplane ℝ (EuclideanSpace ℝ (Fin d)))) : Prop :=
  ∀ S ⊆ H, S.card = d → ∃! x : EuclideanSpace ℝ (Fin d), ∀ h ∈ S, x ∈ h

/-- Characterization of `HyperplanesInGeneralPosition`. -/
@[simp]
lemma hyperplanesInGeneralPosition_iff {d : ℕ}
    {H : Finset (HyperplaneArrangement.AffineHyperplane ℝ (EuclideanSpace ℝ (Fin d)))} :
    HyperplanesInGeneralPosition d H ↔
      ∀ S ⊆ H, S.card = d → ∃! x : EuclideanSpace ℝ (Fin d), ∀ h ∈ S, x ∈ h := by rfl

/-- Any subcollection of hyperplanes in general position remains in general position. -/
theorem HyperplanesInGeneralPosition.subset {d : ℕ}
    {H₁ H₂ : Finset (HyperplaneArrangement.AffineHyperplane ℝ (EuclideanSpace ℝ (Fin d)))}
    (hH₂ : HyperplanesInGeneralPosition d H₂) (hsub : H₁ ⊆ H₂) :
    HyperplanesInGeneralPosition d H₁ :=
  fun S hSH₁ ↦ hH₂ S (hSH₁.trans hsub)

/-- The vertex set $V(H)$ of a hyperplane arrangement `H` in $\mathbb{R}^d$. -/
def arrangementVertices (d : ℕ)
    (H : Finset (HyperplaneArrangement.AffineHyperplane ℝ (EuclideanSpace ℝ (Fin d)))) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∃ S ⊆ H, S.card = d ∧ (∀ h ∈ S, x ∈ h) ∧ ∀ y, (∀ h ∈ S, y ∈ h) → y = x}

/-- Membership characterization of `arrangementVertices`. -/
@[simp]
lemma mem_arrangementVertices_iff {d : ℕ}
    {H : Finset (HyperplaneArrangement.AffineHyperplane ℝ (EuclideanSpace ℝ (Fin d)))}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ arrangementVertices d H ↔
      ∃ S ⊆ H, S.card = d ∧ (∀ h ∈ S, x ∈ h) ∧ ∀ y, (∀ h ∈ S, y ∈ h) → y = x := by rfl

/-- A hyperplane arrangement `H` in $\mathbb{R}^d$ ($d \ge 1$) is one-sided if all vertices of
$V(H)$ lie on one closed side of the coordinate hyperplane $x_d = 0$. -/
def IsOneSidedArrangement {d : ℕ} (hd : 1 ≤ d)
    (H : Finset (HyperplaneArrangement.AffineHyperplane ℝ (EuclideanSpace ℝ (Fin d)))) : Prop :=
  (∀ v ∈ arrangementVertices d H, 0 ≤ v ⟨d - 1, by omega⟩) ∨
    (∀ v ∈ arrangementVertices d H, v ⟨d - 1, by omega⟩ ≤ 0)

/-- Characterization of `IsOneSidedArrangement`. -/
@[simp]
lemma isOneSidedArrangement_iff {d : ℕ} {hd : 1 ≤ d}
    {H : Finset (HyperplaneArrangement.AffineHyperplane ℝ (EuclideanSpace ℝ (Fin d)))} :
    IsOneSidedArrangement hd H ↔
      (∀ v ∈ arrangementVertices d H, 0 ≤ v ⟨d - 1, by omega⟩) ∨
        (∀ v ∈ arrangementVertices d H, v ⟨d - 1, by omega⟩ ≤ 0) := by rfl

/-- Every set of `N` hyperplanes in general position in $\mathbb{R}^d$ ($d \ge 1$) contains a
one-sided subarrangement of size `n`. -/
def HasOneSidedSubarrangement (d : ℕ) (hd : 1 ≤ d) (n N : ℕ) : Prop :=
  ∀ H : Finset (HyperplaneArrangement.AffineHyperplane ℝ (EuclideanSpace ℝ (Fin d))),
    H.card = N → HyperplanesInGeneralPosition d H →
      ∃ A ⊆ H, A.card = n ∧ IsOneSidedArrangement hd A

/-- Characterization of `HasOneSidedSubarrangement`. -/
@[simp]
lemma hasOneSidedSubarrangement_iff {d : ℕ} {hd : 1 ≤ d} {n N : ℕ} :
    HasOneSidedSubarrangement d hd n N ↔
      ∀ H : Finset (HyperplaneArrangement.AffineHyperplane ℝ (EuclideanSpace ℝ (Fin d))),
        H.card = N → HyperplanesInGeneralPosition d H →
          ∃ A ⊆ H, A.card = n ∧ IsOneSidedArrangement hd A := by rfl

/-- Upward monotonicity of `HasOneSidedSubarrangement` in the ambient cardinality `N`. -/
theorem HasOneSidedSubarrangement.of_le {d : ℕ} {hd : 1 ≤ d} {n N M : ℕ}
    (h : HasOneSidedSubarrangement d hd n N) (hNM : N ≤ M) :
    HasOneSidedSubarrangement d hd n M := by
  intro H hcard hgp
  obtain ⟨H', hH'H, hH'card⟩ := Finset.exists_subset_card_eq (hNM.trans_eq hcard.symm)
  obtain ⟨A, hAH', hAcard, hA⟩ := h H' hH'card (hgp.subset hH'H)
  exact ⟨A, hAH'.trans hH'H, hAcard, hA⟩

private lemma hasOneSidedSubarrangement_hypergraphRamsey₂ {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    HasOneSidedSubarrangement d hd n (Finset.hypergraphRamsey₂ d n n) := by
  classical
  intro H hcard _
  let e : Fin (Finset.hypergraphRamsey₂ d n n) ≃ H :=
    (Fintype.equivFinOfCardEq (by simp [hcard])).symm
  have hram : Finset.IsHypergraphRamsey₂ d H n n :=
    (Finset.Equiv.isHypergraphRamsey₂_iff e).mp (Finset.isHypergraphRamsey₂_hypergraphRamsey₂ d n n)
  let c : {s : Finset H // s.card = d} → Fin 2 := fun s ↦
    if ∃ x : EuclideanSpace ℝ (Fin d), (∀ h ∈ s.1, x ∈ h.1) ∧ 0 < x ⟨d - 1, by omega⟩ then 0
    else 1
  rcases Finset.isHypergraphRamsey₂_iff.mp hram c with
    ⟨S, hScard, hSmono⟩ | ⟨T, hTcard, hTmono⟩
  · refine ⟨S.map (.subtype _), fun h hh ↦ by obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp hh; exact u.2,
      by simp [hScard], Or.inl fun v ⟨B, hBA, hBcard, _, huniq⟩ ↦ ?_⟩
    obtain ⟨s, hsS, hscard, hsmap⟩ := exists_preimage_map (.subtype _) hBA
    have hc0 : c ⟨s, hscard.trans hBcard⟩ = 0 :=
      Finset.isUniformMono_iff.mp hSmono s (hscard.trans hBcard) hsS
    have hex : ∃ x : EuclideanSpace ℝ (Fin d),
        (∀ h ∈ s, x ∈ h.1) ∧ 0 < x ⟨d - 1, by omega⟩ := by
      by_contra hnot; exact absurd (hc0.symm.trans (ite_eq_right hnot)) (by decide)
    obtain ⟨x, hxs, hxpos⟩ := hex
    have hxB : ∀ h ∈ B, x ∈ h := fun h hh ↦ by
      rw [← hsmap] at hh; obtain ⟨u, hus, rfl⟩ := Finset.mem_map.mp hh; exact hxs u hus
    exact (huniq x hxB) ▸ hxpos.le
  · refine ⟨T.map (.subtype _), fun h hh ↦ by obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp hh; exact u.2,
      by simp [hTcard], Or.inr fun v ⟨B, hBA, hBcard, hvB, _⟩ ↦ ?_⟩
    obtain ⟨s, hsT, hscard, hsmap⟩ := exists_preimage_map (.subtype _) hBA
    have hc1 : c ⟨s, hscard.trans hBcard⟩ = 1 :=
      Finset.isUniformMono_iff.mp hTmono s (hscard.trans hBcard) hsT
    by_contra hnot
    have hvs : ∀ h ∈ s, v ∈ h.1 := fun h hh ↦
      hvB h.1 (by rw [← hsmap]; exact Finset.mem_map.mpr ⟨h, hh, rfl⟩)
    exact absurd ((ite_eq_left ⟨v, hvs, not_le.mp hnot⟩ :
      c ⟨s, hscard.trans hBcard⟩ = 0).symm.trans hc1) (by decide)

/-- Existence of a finite Ramsey threshold for one-sided hyperplane subarrangements. -/
theorem exists_hasOneSidedSubarrangement {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    ∃ N, HasOneSidedSubarrangement d hd n N :=
  ⟨Finset.hypergraphRamsey₂ d n n, hasOneSidedSubarrangement_hypergraphRamsey₂ hd n⟩

/-- The one-sided hyperplane Ramsey number $\mathrm{OSH}_d(n)$. -/
noncomputable def oneSidedHyperplaneNumber (d : ℕ) (hd : 1 ≤ d) (n : ℕ) : ℕ :=
  sInf {N : ℕ | HasOneSidedSubarrangement d hd n N}

/-- Definitional characterization of `oneSidedHyperplaneNumber`. -/
lemma oneSidedHyperplaneNumber_def (d : ℕ) (hd : 1 ≤ d) (n : ℕ) :
    oneSidedHyperplaneNumber d hd n = sInf {N : ℕ | HasOneSidedSubarrangement d hd n N} := by rfl

/-- Attainment of `HasOneSidedSubarrangement` at `oneSidedHyperplaneNumber d hd n`. -/
theorem hasOneSidedSubarrangement_oneSidedHyperplaneNumber {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    HasOneSidedSubarrangement d hd n (oneSidedHyperplaneNumber d hd n) := by
  rw [oneSidedHyperplaneNumber_def]
  exact Nat.sInf_mem (s := {N : ℕ | HasOneSidedSubarrangement d hd n N})
    (exists_hasOneSidedSubarrangement hd n)

/-- Threshold characterization of `oneSidedHyperplaneNumber`. -/
@[simp]
theorem oneSidedHyperplaneNumber_le_iff {d : ℕ} {hd : 1 ≤ d} {n N : ℕ} :
    oneSidedHyperplaneNumber d hd n ≤ N ↔ HasOneSidedSubarrangement d hd n N :=
  ⟨fun hle ↦ (hasOneSidedSubarrangement_oneSidedHyperplaneNumber hd n).of_le hle,
    fun h ↦ Nat.sInf_le h⟩

/-- The hypergraph Ramsey upper bound $\mathrm{OSH}_d(n) \le R_d(n, n)$. -/
theorem oneSidedHyperplaneNumber_le_hypergraphRamsey₂ {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    oneSidedHyperplaneNumber d hd n ≤ Finset.hypergraphRamsey₂ d n n :=
  oneSidedHyperplaneNumber_le_iff.mpr (hasOneSidedSubarrangement_hypergraphRamsey₂ hd n)

end OneSidedHyperplanes

/-! ### 4. Vandermonde Hyperplane System -/

section VandermondeHyperplanes

private noncomputable def vandermondeLinearForm (d : ℕ) (x : ℝ) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ where
  toFun ξ := ∑ j : Fin d, x ^ j.val * ξ j
  map_add' _ _ := by simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma vandermondeLinearForm_ne_zero {d : ℕ} (hd : 1 ≤ d) (x : ℝ) :
    vandermondeLinearForm d x ≠ 0 := fun h0 ↦ by
  let e₀ : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 fun j : Fin d ↦ if j = ⟨0, hd⟩ then 1 else 0
  have heval : vandermondeLinearForm d x e₀ = 0 := by rw [h0]; rfl
  have hone : vandermondeLinearForm d x e₀ = 1 := by simp [vandermondeLinearForm, e₀, mul_ite]
  exact one_ne_zero (hone.symm.trans heval)

/-- The Vandermonde affine hyperplane $\{\xi \in \mathbb{R}^d : \sum_{j=0}^{d-1} x^j \xi_j = y\}$
associated to $p = (x, y) \in \mathbb{R}^2$ ($d \ge 1$). -/
noncomputable def vandermondeHyperplane {d : ℕ} (hd : 1 ≤ d) (p : ℝ × ℝ) :
    HyperplaneArrangement.AffineHyperplane ℝ (EuclideanSpace ℝ (Fin d)) :=
  HyperplaneArrangement.AffineHyperplane.mkOfDual (vandermondeLinearForm_ne_zero hd p.1) p.2

/-- Membership characterization for `vandermondeHyperplane`. -/
@[simp]
lemma mem_vandermondeHyperplane_iff {d : ℕ} {hd : 1 ≤ d} {p : ℝ × ℝ}
    {ξ : EuclideanSpace ℝ (Fin d)} :
    ξ ∈ vandermondeHyperplane hd p ↔ ∑ j : Fin d, p.1 ^ j.val * ξ j = p.2 := by
  rw [vandermondeHyperplane, HyperplaneArrangement.AffineHyperplane.mem_mkOfDual_iff]
  rfl

/-- For `d ≥ 2`, distinct planar points determine distinct Vandermonde hyperplanes. -/
theorem vandermondeHyperplane_injective {d : ℕ} (hd : 2 ≤ d) :
    Function.Injective (vandermondeHyperplane (by omega : 1 ≤ d)) := by
  intro p₁ p₂ h
  let j₀ : Fin d := ⟨0, by omega⟩
  let j₁ : Fin d := ⟨1, by omega⟩
  let ξ₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j : Fin d ↦ if j = j₀ then p₁.2 else 0
  have h0₁ : ξ₀ ∈ vandermondeHyperplane (by omega : 1 ≤ d) p₁ := by simp [ξ₀, j₀, mul_ite]
  rw [h] at h0₁
  have hy : p₁.2 = p₂.2 := by simpa [ξ₀, j₀, mul_ite] using h0₁
  let ξ₁ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j : Fin d ↦
    (if j = j₀ then p₁.2 - p₁.1 else 0) + (if j = j₁ then 1 else 0)
  have h1₁ : ξ₁ ∈ vandermondeHyperplane (by omega : 1 ≤ d) p₁ := by
    simp [ξ₁, j₀, j₁, mul_add, Finset.sum_add_distrib, mul_ite]
  rw [h] at h1₁
  have h1₂ : p₁.2 - p₁.1 + p₂.1 = p₂.2 := by
    simpa [ξ₁, j₀, j₁, mul_add, Finset.sum_add_distrib, mul_ite] using h1₁
  exact Prod.ext (by linarith) hy

/-- For `d ≥ 2`, composing `vandermondeHyperplane` with a planar family having injective
$x$-coordinates is injective. -/
theorem vandermondeHyperplane_comp_injective {d : ℕ} {ι : Type*} (hd : 2 ≤ d)
    {p : ι → ℝ × ℝ} (hx : Function.Injective (fun i ↦ (p i).1)) :
    Function.Injective (vandermondeHyperplane (by omega : 1 ≤ d) ∘ p) :=
  (vandermondeHyperplane_injective hd).comp fun _ _ h ↦ hx (congrArg Prod.fst h)

/-- Unique intersection of `k + 1` Vandermonde hyperplanes in $\mathbb{R}^{k+1}$: for pairwise
distinct $x$-coordinates, the hyperplanes `vandermondeHyperplane (Nat.succ_pos k) (q i)`
intersect at a unique point `ξ` whose last coordinate equals `pointDividedDiff q`. -/
theorem vandermondeHyperplane_unique_inter {k : ℕ} {q : Fin (k + 1) → ℝ × ℝ}
    (hx : Function.Injective (fun i ↦ (q i).1)) :
    ∃ ξ : EuclideanSpace ℝ (Fin (k + 1)),
      (∀ i : Fin (k + 1), ξ ∈ vandermondeHyperplane (Nat.succ_pos k) (q i)) ∧
      (∀ η : EuclideanSpace ℝ (Fin (k + 1)),
        (∀ i : Fin (k + 1), η ∈ vandermondeHyperplane (Nat.succ_pos k) (q i)) → η = ξ) ∧
      ξ (Fin.last k) = pointDividedDiff q := by
  let L := Lagrange.interpolate Finset.univ (fun i ↦ (q i).1) (fun i ↦ (q i).2)
  let ξ : EuclideanSpace ℝ (Fin (k + 1)) := WithLp.toLp 2 fun j : Fin (k + 1) ↦ L.coeff j.val
  have hξ_mem : ∀ i : Fin (k + 1), ξ ∈ vandermondeHyperplane (Nat.succ_pos k) (q i) := fun i ↦ by
    rw [mem_vandermondeHyperplane_iff]
    simpa only [ξ, mul_comm] using lagrange_interpolate_eval_sum hx i
  refine ⟨ξ, hξ_mem, fun η hη ↦ ?_, (pointDividedDiff_eq_coeff_interpolate hx).symm⟩
  have hzero : (fun j : Fin (k + 1) ↦ η j - ξ j) = 0 :=
    Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero hx fun i ↦ by
      simp only [mul_sub, Finset.sum_sub_distrib, mem_vandermondeHyperplane_iff.mp (hη i),
        mem_vandermondeHyperplane_iff.mp (hξ_mem i), sub_self]
  ext j; exact sub_eq_zero.mp (congrFun hzero j)

/-- For $k \ge 1$, the Vandermonde hyperplanes of a planar sequence with injective $x$-coordinates
form an arrangement in general position in $\mathbb{R}^{k+1}$. -/
theorem hyperplanesInGeneralPosition_vandermonde {k N : ℕ} (hk : 1 ≤ k)
    {p : Fin N → ℝ × ℝ} (hx : Function.Injective (fun i ↦ (p i).1)) :
    HyperplanesInGeneralPosition (k + 1)
      (Finset.univ.map ⟨vandermondeHyperplane (Nat.succ_pos k) ∘ p,
        vandermondeHyperplane_comp_injective (by omega) hx⟩) := by
  let emb : Fin N ↪ HyperplaneArrangement.AffineHyperplane ℝ (EuclideanSpace ℝ (Fin (k + 1))) :=
    ⟨vandermondeHyperplane (Nat.succ_pos k) ∘ p, vandermondeHyperplane_comp_injective (by omega) hx⟩
  intro S hS hScard
  obtain ⟨I, -, hIcard, hImap⟩ := exists_preimage_map emb hS
  let f : Fin (k + 1) ↪o Fin N := I.orderEmbOfFin (hIcard.trans hScard)
  obtain ⟨ξ, hξ_mem, hξ_uniq, -⟩ := vandermondeHyperplane_unique_inter (hx.comp f.injective)
  refine ⟨ξ, fun h hh ↦ ?_, fun η hη ↦ ?_⟩
  · rw [← hImap] at hh; obtain ⟨i, hiI, rfl⟩ := Finset.mem_map.mp hh
    obtain ⟨j, rfl⟩ := (Finset.range_orderEmbOfFin I (hIcard.trans hScard)).symm.subset hiI
    exact hξ_mem j
  · refine hξ_uniq η fun j ↦ hη (emb (f j)) ?_
    rw [← hImap]; exact Finset.mem_map.mpr ⟨f j, Finset.orderEmbOfFin_mem I _ j, rfl⟩

/-- Every strictly increasing `(k + 1)`-subsequence `f` produces a vertex of the Vandermonde
hyperplane arrangement whose last coordinate equals `pointDividedDiff (p ∘ f)`. -/
theorem mem_arrangementVertices_vandermonde_last {k N : ℕ} (hk : 1 ≤ k)
    {p : Fin N → ℝ × ℝ} (hx : Function.Injective (fun i ↦ (p i).1))
    (f : Fin (k + 1) ↪o Fin N) :
    ∃ v ∈ arrangementVertices (k + 1)
      (Finset.univ.map ⟨vandermondeHyperplane (Nat.succ_pos k) ∘ p,
        vandermondeHyperplane_comp_injective (by omega) hx⟩),
      v (Fin.last k) = pointDividedDiff (p ∘ f) := by
  let emb : Fin N ↪ HyperplaneArrangement.AffineHyperplane ℝ (EuclideanSpace ℝ (Fin (k + 1))) :=
    ⟨vandermondeHyperplane (Nat.succ_pos k) ∘ p, vandermondeHyperplane_comp_injective (by omega) hx⟩
  obtain ⟨ξ, hξ_mem, hξ_uniq, hξ_last⟩ := vandermondeHyperplane_unique_inter (hx.comp f.injective)
  let S := (Finset.univ.map f.toEmbedding).map emb
  refine ⟨ξ, ⟨S, Finset.map_subset_map.mpr (Finset.subset_univ _), by simp [S],
    fun h hh ↦ ?_, fun η hη ↦ ?_⟩, hξ_last⟩
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hh
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hi; exact hξ_mem j
  · exact hξ_uniq η fun j ↦ hη (emb (f j))
      (Finset.mem_map.mpr ⟨f j, Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩, rfl⟩)

end VandermondeHyperplanes

end Papers.arxiv_1111_3824
