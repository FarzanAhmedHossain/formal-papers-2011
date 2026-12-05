module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Wang, "A Posteriori Error Estimates for
   Energy-Based Quasicontinuum Approximations of a Periodic Chain", arXiv:1112.5480 (v1),
   https://arxiv.org/abs/1112.5480. Original paper copyright (c) 2011 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1112_5480.BondResidualSplit

import Mathlib.Algebra.BigOperators.Fin

/-!
# Crossing-Bond Geometry, Active-Node Partition & Master Sum Reduction

Formalizes periodic element navigation (`qcNextElem`, `qcPrevElem`, `qcNextShift`), active node
classification (`laNode`, `raNode`, `interiorContNodes`, `activeNodes`), minimum `2 * ε` active-node
spacing (`activeNode_shift_spacing`, `QCMesh.two_le_N`), crossing bonds (`modAtomBond`,
`crossingBond`), and the master crossing-bond sum reductions `sum_bond_eq_sum_crossing` and
`sum_bond_eq_sum_crossing_split` from Hao Wang, *A Posteriori Error Estimates for Energy-Based
Quasicontinuum Approximations of a Periodic Chain* (`arXiv:1112.5480v1`, Section 3.2 and
Appendix A), under standard Lean axioms.

## Main declarations

* `qcNextElem`, `qcPrevElem`, `qcNextShift`, `nodes_qcNextElem_castSucc`, `nodes_qcNextElem_succ`.
* `laNode`, `raNode`, `isInteriorContNode`, `isActiveNode`, `interiorContNodes`, `activeNodes`,
  `sum_activeNodes_eq`, `isContinuumElem_zero`, `isContinuumElem_last`, `activeNode_trichotomy`.
* `modAtomBond`, `crossingBond`, `activeNode_shift_spacing`, `QCMesh.two_le_N`,
  `sum_bond_eq_sum_crossing`, `sum_bond_eq_sum_crossing_split`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_1112_5480

open MeasureTheory Set Filter

/-- Periodic successor element `k + 1 mod K` on `M`. -/
def qcNextElem {N : ℕ} (M : QCMesh N) (k : Fin M.K) : Fin M.K :=
  if h : k.val + 1 < M.K then ⟨k.val + 1, h⟩ else ⟨0, M.hK⟩

/-- Periodic predecessor element `k - 1 mod K` on `M`. -/
def qcPrevElem {N : ℕ} (M : QCMesh N) (k : Fin M.K) : Fin M.K :=
  if k.val = 0 then ⟨M.K - 1, by have := M.hK; omega⟩ else ⟨k.val - 1, by omega⟩

/-- Period shift `0` or `1` aligning `(qcNextElem M p)` immediately to the right of `p.succ`. -/
def qcNextShift {N : ℕ} (M : QCMesh N) (p : Fin M.K) : ℤ :=
  if p.val + 1 < M.K then 0 else 1

/-- Definitional unfolding of `qcNextElem`. -/
theorem qcNextElem_def {N : ℕ} (M : QCMesh N) (k : Fin M.K) :
    qcNextElem M k = if h : k.val + 1 < M.K then ⟨k.val + 1, h⟩ else ⟨0, M.hK⟩ := by rfl

/-- Definitional unfolding of `qcPrevElem`. -/
theorem qcPrevElem_def {N : ℕ} (M : QCMesh N) (k : Fin M.K) :
    qcPrevElem M k = if k.val = 0 then ⟨M.K - 1, by have := M.hK; omega⟩
      else ⟨k.val - 1, by omega⟩ := by rfl

/-- Definitional unfolding of `qcNextShift`. -/
theorem qcNextShift_def {N : ℕ} (M : QCMesh N) (p : Fin M.K) :
    qcNextShift M p = if p.val + 1 < M.K then 0 else 1 := by rfl

@[simp]
theorem qcPrevElem_qcNextElem {N : ℕ} (M : QCMesh N) (k : Fin M.K) :
    qcPrevElem M (qcNextElem M k) = k := by
  have hk := k.isLt; rw [qcNextElem_def, qcPrevElem_def]
  by_cases h : k.val + 1 < M.K
  · rw [dite_eq_left h, ite_eq_right (by dsimp only; omega)]; ext; dsimp only; omega
  · rw [dite_eq_right h, ite_eq_left (by dsimp only)]; ext; dsimp only; omega

@[simp]
theorem qcNextElem_qcPrevElem {N : ℕ} (M : QCMesh N) (k : Fin M.K) :
    qcNextElem M (qcPrevElem M k) = k := by
  have hk := k.isLt; rw [qcPrevElem_def, qcNextElem_def]
  by_cases h : k.val = 0
  · rw [ite_eq_left h, dite_eq_right (by dsimp only; omega)]; ext; dsimp only; omega
  · rw [ite_eq_right h, dite_eq_left (by dsimp only; omega)]; ext; dsimp only; omega

/-- Left node of `qcNextElem M p` shifted by `qcNextShift M p` equals `M.nodes p.succ`. -/
theorem nodes_qcNextElem_castSucc {N : ℕ} (M : QCMesh N) (p : Fin M.K) :
    M.nodes (qcNextElem M p).castSucc + (qcNextShift M p : ℝ) = M.nodes p.succ := by
  rw [qcNextElem_def, qcNextShift_def]
  split_ifs with h
  · simp; congr 1
  · have hl : p.succ = Fin.last M.K := by ext; simp [Fin.val_last]; omega
    rw [hl, M.period_eq]; simp

/-- Right node of `qcNextElem M p` shifted by `qcNextShift M p` equals `qcNextNode M p`. -/
theorem nodes_qcNextElem_succ {N : ℕ} (M : QCMesh N) (p : Fin M.K) :
    M.nodes (qcNextElem M p).succ + (qcNextShift M p : ℝ) = qcNextNode M p := by
  rw [qcNextElem_def, qcNextShift_def, qcNextNode_def]; split_ifs with h <;> simp

/-- Periodic node representative `p : Fin M.K` with `p.succ = M.La i` (left interface `La_i`). -/
def laNode {N : ℕ} (M : QCMesh N) (i : Fin M.M) : Fin M.K :=
  ⟨(M.La i).val - 1, by have := M.La_lt_Ra i; have := M.Ra_lt_K i; omega⟩

/-- Periodic node representative `p : Fin M.K` with `p.succ = M.Ra i` (right interface `Ra_i`). -/
def raNode {N : ℕ} (M : QCMesh N) (i : Fin M.M) : Fin M.K :=
  ⟨(M.Ra i).val - 1, by have := M.Ra_lt_K i; omega⟩

/-- Definitional unfolding of `laNode`. -/
theorem laNode_def {N : ℕ} (M : QCMesh N) (i : Fin M.M) :
    laNode M i = ⟨(M.La i).val - 1, by have := M.La_lt_Ra i; have := M.Ra_lt_K i; omega⟩ := by
  rfl

/-- Definitional unfolding of `raNode`. -/
theorem raNode_def {N : ℕ} (M : QCMesh N) (i : Fin M.M) :
    raNode M i = ⟨(M.Ra i).val - 1, by have := M.Ra_lt_K i; omega⟩ := by rfl

@[simp]
theorem laNode_succ {N : ℕ} (M : QCMesh N) (i : Fin M.M) :
    (laNode M i).succ = M.La i := by
  ext; simp [laNode_def]; have := M.La_pos i; omega

@[simp]
theorem raNode_succ {N : ℕ} (M : QCMesh N) (i : Fin M.M) :
    (raNode M i).succ = M.Ra i := by
  ext; simp [raNode_def]; have := M.La_pos i; have := M.La_lt_Ra i; omega

/-- Interior continuum node predicate: both adjacent elements `p` and `qcNextElem M p` lie in
`Ω_c`. -/
def isInteriorContNode {N : ℕ} (M : QCMesh N) (p : Fin M.K) : Prop :=
  M.isContinuumElem p ∧ M.isContinuumElem (qcNextElem M p)

/-- Active node predicate: at least one adjacent element lies in `Ω_c` (`La_i`, `Ra_i`, or interior
continuum node). -/
def isActiveNode {N : ℕ} (M : QCMesh N) (p : Fin M.K) : Prop :=
  M.isContinuumElem p ∨ M.isContinuumElem (qcNextElem M p)

/-- Finset of interior continuum nodes (`p : Fin M.K` with both adjacent elements in `Ω_c`). -/
def interiorContNodes {N : ℕ} (M : QCMesh N) : Finset (Fin M.K) :=
  @Finset.filter (Fin M.K) (isInteriorContNode M) (Classical.decPred _) Finset.univ

/-- Finset of active periodic nodes (`La_i`, `Ra_i`, and `interiorContNodes`). -/
def activeNodes {N : ℕ} (M : QCMesh N) : Finset (Fin M.K) :=
  @Finset.filter (Fin M.K) (isActiveNode M) (Classical.decPred _) Finset.univ

/-- Definitional characterization of `isInteriorContNode`. -/
theorem isInteriorContNode_def {N : ℕ} (M : QCMesh N) (p : Fin M.K) :
    isInteriorContNode M p ↔ M.isContinuumElem p ∧ M.isContinuumElem (qcNextElem M p) := by rfl

/-- Definitional characterization of `isActiveNode`. -/
theorem isActiveNode_def {N : ℕ} (M : QCMesh N) (p : Fin M.K) :
    isActiveNode M p ↔ M.isContinuumElem p ∨ M.isContinuumElem (qcNextElem M p) := by rfl

/-- Definitional characterization of membership in `interiorContNodes`. -/
theorem mem_interiorContNodes_iff {N : ℕ} (M : QCMesh N) (p : Fin M.K) :
    p ∈ interiorContNodes M ↔ isInteriorContNode M p := by
  simp [interiorContNodes]

/-- Definitional characterization of membership in `activeNodes`. -/
theorem mem_activeNodes_iff {N : ℕ} (M : QCMesh N) (p : Fin M.K) :
    p ∈ activeNodes M ↔ isActiveNode M p := by
  simp [activeNodes]

/-- Element `0` of every `QCMesh` lies in the continuum region. -/
theorem isContinuumElem_zero {N : ℕ} (M : QCMesh N) : M.isContinuumElem ⟨0, M.hK⟩ := by
  rw [M.isContinuumElem_def, M.isAtomElem_def]
  rintro ⟨i, h1, _⟩; simp only [] at h1; have := M.La_pos i; omega

/-- Element `K - 1` of every `QCMesh` lies in the continuum region. -/
theorem isContinuumElem_last {N : ℕ} (M : QCMesh N) :
    M.isContinuumElem ⟨M.K - 1, by have := M.hK; omega⟩ := by
  rw [M.isContinuumElem_def, M.isAtomElem_def]
  rintro ⟨i, _, h2⟩; simp only [] at h2; have := M.Ra_lt_K i; have := M.hK; omega

/-- Interface trichotomy identifying `(Ω_c, Ω_a)` nodes as `laNode M i` and `(Ω_a, Ω_c)` nodes
as `raNode M i`. -/
theorem activeNode_trichotomy {N : ℕ} (M : QCMesh N) (p : Fin M.K) :
    (M.isContinuumElem p ∧ M.isAtomElem (qcNextElem M p) ↔ ∃ i : Fin M.M, p = laNode M i) ∧
    (M.isAtomElem p ∧ M.isContinuumElem (qcNextElem M p) ↔ ∃ i : Fin M.M, p = raNode M i) := by
  have hlt_of_atom : ∀ q : Fin M.K, M.isAtomElem q → q.val + 1 < M.K := fun q hq ↦ by
    obtain ⟨i, _, h2⟩ := (M.isAtomElem_def q).mp hq; have := M.Ra_lt_K i; omega
  have hlt_of_next : M.isAtomElem (qcNextElem M p) → p.val + 1 < M.K := fun hn ↦ by
    by_contra h; rw [qcNextElem_def, dite_eq_right h] at hn
    exact (M.isContinuumElem_def _).mp (isContinuumElem_zero M) hn
  refine ⟨⟨fun ⟨hc, ha⟩ ↦ ?_, ?_⟩, ⟨fun ⟨ha, hc⟩ ↦ ?_, ?_⟩⟩
  · have hp := hlt_of_next ha; rw [qcNextElem_def, dite_eq_left hp, M.isAtomElem_def] at ha
    obtain ⟨i, h1, h2⟩ := ha; simp only [] at h1 h2
    have hnot : ¬ (M.La i).val ≤ p.val := fun hl ↦
      (M.isContinuumElem_def p).mp hc ((M.isAtomElem_def p).mpr ⟨i, hl, by omega⟩)
    exact ⟨i, by ext; rw [laNode_def]; dsimp only; omega⟩
  · rintro ⟨i, rfl⟩
    have hp : (laNode M i).val + 1 < M.K := by
      rw [laNode_def]; dsimp only
      have := M.La_pos i; have := M.La_lt_Ra i; have := M.Ra_lt_K i; omega
    refine ⟨?_, ?_⟩
    · rw [M.isContinuumElem_def, M.isAtomElem_def]; rintro ⟨j, h1, h2⟩
      rw [laNode_def] at h1 h2; dsimp only at h1 h2; have := M.La_pos i
      rcases lt_trichotomy j i with hji | rfl | hij
      · have := M.Ra_lt_La hji; omega
      · omega
      · have := M.Ra_lt_La hij; have := M.La_lt_Ra i; omega
    · rw [qcNextElem_def, dite_eq_left hp, M.isAtomElem_def]; refine ⟨i, ?_, ?_⟩
      · change (M.La i).val ≤ (laNode M i).val + 1; rw [laNode_def]; dsimp only
        have := M.La_pos i; omega
      · change ((laNode M i).val + 1) + 1 ≤ (M.Ra i).val; rw [laNode_def]; dsimp only
        have := M.La_pos i; have := M.La_lt_Ra i; omega
  · have hp := hlt_of_atom p ha; obtain ⟨i, h1, h2⟩ := (M.isAtomElem_def p).mp ha
    rw [qcNextElem_def, dite_eq_left hp, M.isContinuumElem_def, M.isAtomElem_def] at hc
    have hnot : ¬ p.val + 2 ≤ (M.Ra i).val := fun hr ↦ hc ⟨i, by dsimp only; omega, hr⟩
    exact ⟨i, by ext; rw [raNode_def]; dsimp only; omega⟩
  · rintro ⟨i, rfl⟩
    have hp : (raNode M i).val + 1 < M.K := by
      rw [raNode_def]; dsimp only
      have := M.La_pos i; have := M.La_lt_Ra i; have := M.Ra_lt_K i; omega
    refine ⟨(M.isAtomElem_def _).mpr ⟨i, ?_, ?_⟩, ?_⟩
    · rw [raNode_def]; dsimp only; have := M.La_lt_Ra i; omega
    · rw [raNode_def]; dsimp only; have := M.La_pos i; have := M.La_lt_Ra i; omega
    · rw [qcNextElem_def, dite_eq_left hp, M.isContinuumElem_def, M.isAtomElem_def]
      rintro ⟨j, h1, h2⟩; simp only [raNode_def] at h1 h2
      have := M.La_pos i; have := M.La_lt_Ra i
      rcases lt_trichotomy j i with hji | rfl | hij
      · have := M.Ra_lt_La hji; have := M.La_lt_Ra j; omega
      · omega
      · have := M.Ra_lt_La hij; omega

/-- Injectivity of `laNode M` on `Fin M.M`. -/
theorem laNode_injective {N : ℕ} (M : QCMesh N) : Function.Injective (laNode M) :=
  fun i j h ↦ by_contra fun hne ↦ by
    have h1 : M.La i = M.La j := by rw [← laNode_succ M i, h, laNode_succ M j]
    rcases lt_or_gt_of_ne hne with hij | hji
    · have := lt_trans (M.La_lt_Ra i) (M.Ra_lt_La hij); rw [h1] at this; exact lt_irrefl _ this
    · have := lt_trans (M.La_lt_Ra j) (M.Ra_lt_La hji); rw [h1] at this; exact lt_irrefl _ this

/-- Injectivity of `raNode M` on `Fin M.M`. -/
theorem raNode_injective {N : ℕ} (M : QCMesh N) : Function.Injective (raNode M) :=
  fun i j h ↦ by_contra fun hne ↦ by
    have h1 : M.Ra i = M.Ra j := by rw [← raNode_succ M i, h, raNode_succ M j]
    rcases lt_or_gt_of_ne hne with hij | hji
    · have := lt_trans (M.Ra_lt_La hij) (M.La_lt_Ra j); rw [h1] at this; exact lt_irrefl _ this
    · have := lt_trans (M.Ra_lt_La hji) (M.La_lt_Ra i); rw [h1] at this; exact lt_irrefl _ this

/-- Partition of `activeNodes M` into `laNode`, `raNode`, and `interiorContNodes`. -/
theorem sum_activeNodes_eq {N : ℕ} (M : QCMesh N) {α : Type*} [AddCommMonoid α]
    (g : Fin M.K → α) :
    (∑ p ∈ activeNodes M, g p) =
      (∑ i : Fin M.M, g (laNode M i)) + (∑ i : Fin M.M, g (raNode M i)) +
        (∑ p ∈ interiorContNodes M, g p) := by
  classical
  let S_la := Finset.univ.image (laNode M); let S_ra := Finset.univ.image (raNode M)
  have hmem_la : ∀ p, p ∈ S_la ↔ M.isContinuumElem p ∧ M.isAtomElem (qcNextElem M p) := fun p ↦ by
    simp [S_la, (activeNode_trichotomy M p).1, eq_comm]
  have hmem_ra : ∀ p, p ∈ S_ra ↔ M.isAtomElem p ∧ M.isContinuumElem (qcNextElem M p) := fun p ↦ by
    simp [S_ra, (activeNode_trichotomy M p).2, eq_comm]
  have hunion : activeNodes M = (S_la ∪ S_ra) ∪ interiorContNodes M := by
    ext p; simp only [mem_activeNodes_iff, mem_interiorContNodes_iff, Finset.mem_union,
      hmem_la, hmem_ra, isActiveNode_def, isInteriorContNode_def, M.isContinuumElem_def]; tauto
  have hd1 : Disjoint S_la S_ra := Finset.disjoint_left.mpr fun p h1 h2 ↦
    ((M.isContinuumElem_def p).mp ((hmem_la p).mp h1).1) ((hmem_ra p).mp h2).1
  have hd2 : Disjoint (S_la ∪ S_ra) (interiorContNodes M) :=
    Finset.disjoint_left.mpr fun p hp hcont ↦ by
      rw [mem_interiorContNodes_iff, isInteriorContNode_def] at hcont
      rcases Finset.mem_union.mp hp with hp1 | hp2
      · exact ((M.isContinuumElem_def _).mp hcont.2) ((hmem_la p).mp hp1).2
      · exact ((M.isContinuumElem_def _).mp hcont.1) ((hmem_ra p).mp hp2).1
  rw [hunion, Finset.sum_union hd2, Finset.sum_union hd1,
    Finset.sum_image (fun i _ j _ h ↦ laNode_injective M h),
    Finset.sum_image (fun i _ j _ h ↦ raNode_injective M h)]

/-- Fundamental bond `(a % N * ε, (a % N + r) * ε)` wrapping atom index `a : ℤ` modulo `N`. -/
def modAtomBond (N : ℕ) (hN : 0 < N) (a : ℤ) (isNext : Bool) : Bond N :=
  ⟨⟨(a % (N : ℤ)).toNat, by
    have := Int.emod_lt_of_pos a (Nat.cast_pos.mpr hN)
    have := Int.emod_nonneg a (Nat.cast_ne_zero.mpr hN.ne'); omega⟩, isNext⟩

/-- Definitional unfolding of `modAtomBond`. -/
theorem modAtomBond_def (N : ℕ) (hN : 0 < N) (a : ℤ) (isNext : Bool) :
    modAtomBond N hN a isNext = ⟨⟨(a % (N : ℤ)).toNat, by
      have := Int.emod_lt_of_pos a (Nat.cast_pos.mpr hN)
      have := Int.emod_nonneg a (Nat.cast_ne_zero.mpr hN.ne'); omega⟩, isNext⟩ := by rfl

@[simp]
theorem range_modAtomBond (N : ℕ) (hN : 0 < N) (a : ℤ) (isNext : Bool) :
    (modAtomBond N hN a isNext).range = if isNext then 2 else 1 := by
  rw [modAtomBond_def, Bond.range_def]

/-- The three crossing bonds (`s = 0, 1, 2`) associated with node `p.succ` (`ℓ = nodeAtomIndex`):
`s = 0` is `(ℓε, (ℓ+1)ε)`, `s = 1` is `((ℓ-1)ε, (ℓ+1)ε)`, and `s = 2` is `(ℓε, (ℓ+2)ε)` mod `1`. -/
def crossingBond {N : ℕ} (M : QCMesh N) (p : Fin M.K) (s : Fin 3) : Bond N :=
  match s.val with
  | 0 => modAtomBond N M.hN (nodeAtomIndex M p.succ) false
  | 1 => modAtomBond N M.hN (nodeAtomIndex M p.succ - 1) true
  | _ => modAtomBond N M.hN (nodeAtomIndex M p.succ) true

/-- Definitional unfolding of `crossingBond`. -/
theorem crossingBond_def {N : ℕ} (M : QCMesh N) (p : Fin M.K) (s : Fin 3) :
    crossingBond M p s = match s.val with
      | 0 => modAtomBond N M.hN (nodeAtomIndex M p.succ) false
      | 1 => modAtomBond N M.hN (nodeAtomIndex M p.succ - 1) true
      | _ => modAtomBond N M.hN (nodeAtomIndex M p.succ) true := by rfl

@[simp] theorem crossingBond_zero {N : ℕ} (M : QCMesh N) (p : Fin M.K) :
    crossingBond M p 0 = modAtomBond N M.hN (nodeAtomIndex M p.succ) false := by rfl
@[simp] theorem crossingBond_one {N : ℕ} (M : QCMesh N) (p : Fin M.K) :
    crossingBond M p 1 = modAtomBond N M.hN (nodeAtomIndex M p.succ - 1) true := by rfl
@[simp] theorem crossingBond_two {N : ℕ} (M : QCMesh N) (p : Fin M.K) :
    crossingBond M p 2 = modAtomBond N M.hN (nodeAtomIndex M p.succ) true := by rfl

/-- Minimum spacing `≥ 2 * ε` between any two distinct shifted active nodes. -/
theorem activeNode_shift_spacing {N : ℕ} (M : QCMesh N) {p₁ p₂ : Fin M.K} {m₁ m₂ : ℤ}
    (hp₁ : isActiveNode M p₁) (hp₂ : isActiveNode M p₂)
    (hlt : M.nodes p₁.succ + (m₁ : ℝ) < M.nodes p₂.succ + (m₂ : ℝ)) :
    2 * atomSpacing N ≤ (M.nodes p₂.succ + (m₂ : ℝ)) - (M.nodes p₁.succ + (m₁ : ℝ)) := by
  have hnext_le : qcNextNode M p₁ + (m₁ : ℝ) ≤ M.nodes p₂.succ + (m₂ : ℝ) := by
    have hp1_hi := M.strictMono.monotone (Fin.le_last p₁.succ)
    have hp2_hi := M.strictMono.monotone (Fin.le_last p₂.succ)
    have hp1_lo := M.strictMono (Fin.succ_pos p₁)
    have hp2_lo := M.strictMono (Fin.succ_pos p₂)
    have hm_ge : m₁ ≤ m₂ := by
      by_contra h; push Not at h
      have : (m₂ : ℝ) + 1 ≤ (m₁ : ℝ) := by exact_mod_cast h
      linarith [M.period_eq]
    rw [qcNextNode_def]; split_ifs with h1
    · rcases eq_or_lt_of_le hm_ge with rfl | hm_lt
      · have hval := M.strictMono.lt_iff_lt.mp (by linarith : M.nodes p₁.succ < M.nodes p₂.succ)
        have hle_idx : (⟨p₁.val + 2, by omega⟩ : Fin (M.K + 1)) ≤ p₂.succ := by
          rw [Fin.lt_def, Fin.val_succ, Fin.val_succ] at hval
          exact Fin.le_iff_val_le_val.mpr (by rw [Fin.val_succ]; dsimp only; omega)
        exact add_le_add_left (M.strictMono.monotone hle_idx) _
      · have hm1 : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast hm_lt
        linarith [M.strictMono.monotone (Fin.le_last ⟨p₁.val + 2, by omega⟩), M.period_eq]
    · have hp1_last : M.nodes p₁.succ = M.nodes 0 + 1 := by
        rw [show p₁.succ = Fin.last M.K by ext; simp [Fin.val_last]; omega, M.period_eq]
      have hm1 : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by
        exact_mod_cast lt_of_le_of_ne hm_ge fun heq ↦ by subst heq; linarith [M.period_eq]
      have := M.hK
      have h1_le : (⟨1, by omega⟩ : Fin (M.K + 1)) ≤ p₂.succ :=
        Fin.le_iff_val_le_val.mpr (by rw [Fin.val_succ]; dsimp only; omega)
      have h0_lt : M.nodes 0 < M.nodes ⟨1, by omega⟩ :=
        M.strictMono (Fin.lt_def.mpr (by change (0 : ℕ) < 1; decide))
      linarith [M.strictMono.monotone h1_le]
  by_cases hc : M.isContinuumElem (qcNextElem M p₁)
  · have hlen := M.continuum_elem_len (qcNextElem M p₁) fun i hi ↦
      (M.isContinuumElem_def _).mp hc ((M.isAtomElem_def _).mpr ⟨i, hi⟩)
    linarith [nodes_qcNextElem_castSucc M p₁, nodes_qcNextElem_succ M p₁]
  · have ha : M.isAtomElem (qcNextElem M p₁) := by
      rw [M.isContinuumElem_def] at hc; exact not_not.mp hc
    obtain ⟨i, rfl⟩ := (activeNode_trichotomy M p₁).1.mp
      ⟨(isActiveNode_def M p₁).mp hp₁ |>.resolve_right hc, ha⟩
    rw [laNode_succ] at hlt ⊢
    have hra_le : M.nodes (M.Ra i) + (m₁ : ℝ) ≤ M.nodes p₂.succ + (m₂ : ℝ) := by
      by_contra h; push Not at h
      have hra_hi := M.strictMono.monotone (Fin.le_last (M.Ra i))
      have hp2_lo := M.strictMono (Fin.succ_pos p₂)
      have hp2_hi := M.strictMono.monotone (Fin.le_last p₂.succ)
      have hla_lo := M.strictMono.monotone (Fin.zero_le (M.La i))
      have hm_eq : m₂ = m₁ := by
        have h1 : ¬ m₂ < m₁ := fun hlt_m ↦ by
          have : (m₂ : ℝ) + 1 ≤ (m₁ : ℝ) := by exact_mod_cast hlt_m
          linarith [M.period_eq, M.La_pos i]
        have h2 : ¬ m₁ < m₂ := fun hlt_m ↦ by
          have : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast hlt_m
          linarith [M.period_eq]
        omega
      subst hm_eq
      have h1 := M.strictMono.lt_iff_lt.mp (by linarith : M.nodes (M.La i) < M.nodes p₂.succ)
      have h2 := M.strictMono.lt_iff_lt.mp (by linarith : M.nodes p₂.succ < M.nodes (M.Ra i))
      rw [Fin.lt_def, Fin.val_succ] at h1 h2
      have := M.Ra_lt_K i
      have hp2_lt : p₂.val + 1 < M.K := by omega
      have ha_left : M.isAtomElem p₂ :=
        (M.isAtomElem_def p₂).mpr ⟨i, by omega, by omega⟩
      have ha_right : M.isAtomElem (qcNextElem M p₂) := by
        rw [qcNextElem_def, dite_eq_left hp2_lt, M.isAtomElem_def]
        exact ⟨i, by dsimp; omega, by dsimp; omega⟩
      rcases (isActiveNode_def M p₂).mp hp₂ with hcL | hcR
      · exact (M.isContinuumElem_def _).mp hcL ha_left
      · exact (M.isContinuumElem_def _).mp hcR ha_right
    linarith [M.atom_subinterval_width i]

/-- Every `QCMesh N` has at least `2` atoms per period (`2 ≤ N`). -/
theorem QCMesh.two_le_N {N : ℕ} (M : QCMesh N) : 2 ≤ N := by
  let p₀ : Fin M.K := ⟨M.K - 1, by have := M.hK; omega⟩
  have hsp := activeNode_shift_spacing M ((isActiveNode_def M p₀).mpr (Or.inl
    (isContinuumElem_last M))) ((isActiveNode_def M p₀).mpr (Or.inl (isContinuumElem_last M)))
    (m₁ := 0) (m₂ := 1) (by push_cast; linarith)
  have hmul := mul_le_mul_of_nonneg_left (show 2 * atomSpacing N ≤ 1 by push_cast at hsp; linarith)
    (Nat.cast_nonneg N)
  rw [← mul_assoc, mul_comm (N : ℝ) 2, mul_assoc, mul_atomSpacing_cancel M.hN, mul_one, mul_one]
    at hmul
  exact_mod_cast hmul

private lemma activeNode_mod_eq_bounds {N : ℕ} (M : QCMesh N) {p₁ p₂ : Fin M.K} {δ₁ δ₂ : ℤ}
    (ha₁ : isActiveNode M p₁) (ha₂ : isActiveNode M p₂)
    (hmod : (nodeAtomIndex M p₁.succ + δ₁) % (N : ℤ) =
      (nodeAtomIndex M p₂.succ + δ₂) % (N : ℤ)) :
    (p₁ = p₂ ∧ (N : ℤ) ∣ (δ₁ - δ₂)) ∨
    (p₁ ≠ p₂ ∧ ∃ m : ℤ,
      (M.nodes p₂.succ + (-m : ℝ)) - M.nodes p₁.succ =
        ((δ₁ - δ₂ : ℝ) + (nodeAtomFrac M p₂.succ - nodeAtomFrac M p₁.succ)) * atomSpacing N ∧
      (∀ C : ℝ, (∀ ⦃q₁ q₂ : Fin M.K⦄ ⦃m₁ m₂ : ℤ⦄, isActiveNode M q₁ → isActiveNode M q₂ →
        M.nodes q₁.succ + (m₁ : ℝ) < M.nodes q₂.succ + (m₂ : ℝ) →
        C * atomSpacing N ≤ (M.nodes q₂.succ + (m₂ : ℝ)) - (M.nodes q₁.succ + (m₁ : ℝ))) →
        C ≤ |(δ₁ - δ₂ : ℝ) + (nodeAtomFrac M p₂.succ - nodeAtomFrac M p₁.succ)|)) := by
  have hN := M.hN; have hε := atomSpacing_pos hN
  obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp
    (show nodeAtomIndex M p₁.succ + δ₁ ≡ nodeAtomIndex M p₂.succ + δ₂ [ZMOD (N : ℤ)] from hmod)
  by_cases hp : p₁ = p₂
  · left; refine ⟨hp, ⟨-m, by subst hp; linarith⟩⟩
  · right; refine ⟨hp, m, ?_, fun C hC ↦ ?_⟩
    · have hmn : (-m : ℝ) = ((-m * (N : ℤ) : ℤ) : ℝ) * atomSpacing N := by
        push_cast; rw [mul_assoc, mul_atomSpacing_cancel hN, mul_one]
      have hmz : (nodeAtomIndex M p₂.succ : ℝ) - (nodeAtomIndex M p₁.succ : ℝ) +
          ((-m * (N : ℤ) : ℤ) : ℝ) = ((δ₁ - δ₂ : ℤ) : ℝ) := by
        exact_mod_cast (show nodeAtomIndex M p₂.succ - nodeAtomIndex M p₁.succ + (-m * (N : ℤ)) =
          δ₁ - δ₂ by linarith)
      rw [nodes_eq_nodeAtomIndex_add_nodeAtomFrac M p₁.succ,
        nodes_eq_nodeAtomIndex_add_nodeAtomFrac M p₂.succ, hmn]
      push_cast at hmz ⊢
      linarith [show ((nodeAtomIndex M p₂.succ : ℝ) + nodeAtomFrac M p₂.succ) * atomSpacing N +
          ((-m * (N : ℤ) : ℤ) : ℝ) * atomSpacing N -
          ((nodeAtomIndex M p₁.succ : ℝ) + nodeAtomFrac M p₁.succ) * atomSpacing N =
          ((nodeAtomIndex M p₂.succ : ℝ) - (nodeAtomIndex M p₁.succ : ℝ) +
            ((-m * (N : ℤ) : ℤ) : ℝ) + (nodeAtomFrac M p₂.succ - nodeAtomFrac M p₁.succ)) *
            atomSpacing N by ring, congrArg (· * atomSpacing N)
          (congrArg (· + (nodeAtomFrac M p₂.succ - nodeAtomFrac M p₁.succ)) hmz)]
    · let x₁ := M.nodes p₁.succ; let x₂ := M.nodes p₂.succ + (-m : ℝ)
      have hne_x : x₁ ≠ x₂ := fun hx ↦ hp <| by
        have hp1_lo := M.strictMono (Fin.succ_pos p₁)
        have hp1_hi := M.strictMono.monotone (Fin.le_last p₁.succ)
        have hp2_lo := M.strictMono (Fin.succ_pos p₂)
        have hp2_hi := M.strictMono.monotone (Fin.le_last p₂.succ)
        have hm0 : m = 0 := by_contra fun hmne ↦ by
          rcases lt_or_gt_of_ne hmne with hmlt | hmgt
          · have : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
            dsimp [x₁, x₂] at hx; linarith [M.period_eq]
          · have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
            dsimp [x₁, x₂] at hx; linarith [M.period_eq]
        subst hm0; simp only [x₁, x₂, Int.cast_zero, neg_zero, add_zero] at hx
        exact Fin.succ_injective _ (M.strictMono.injective hx)
      have hdist : C * atomSpacing N ≤ |x₂ - x₁| := by
        rcases lt_or_gt_of_ne hne_x with hlt | hgt
        · rw [abs_of_pos (sub_pos.mpr hlt)]
          have h1 := hC ha₁ ha₂ (m₁ := 0) (m₂ := -m)
            (by simpa [x₁, x₂, Int.cast_zero, add_zero] using hlt)
          simpa [x₁, x₂, Int.cast_zero, add_zero] using h1
        · rw [abs_of_neg (sub_neg.mpr hgt), neg_sub]
          have h2 := hC ha₂ ha₁ (m₁ := -m) (m₂ := 0)
            (by simpa [x₁, x₂, Int.cast_zero, add_zero] using hgt)
          simpa [x₁, x₂, Int.cast_zero, add_zero] using h2
      have hdiff_eq : x₂ - x₁ = ((δ₁ - δ₂ : ℝ) +
          (nodeAtomFrac M p₂.succ - nodeAtomFrac M p₁.succ)) * atomSpacing N := by
        have hmn : (-m : ℝ) = ((-m * (N : ℤ) : ℤ) : ℝ) * atomSpacing N := by
          push_cast; rw [mul_assoc, mul_atomSpacing_cancel hN, mul_one]
        have hmz : (nodeAtomIndex M p₂.succ : ℝ) - (nodeAtomIndex M p₁.succ : ℝ) +
            ((-m * (N : ℤ) : ℤ) : ℝ) = (δ₁ : ℝ) - (δ₂ : ℝ) := by
          exact_mod_cast (show nodeAtomIndex M p₂.succ - nodeAtomIndex M p₁.succ + (-m * (N : ℤ)) =
            δ₁ - δ₂ by linarith)
        dsimp [x₁, x₂]; rw [nodes_eq_nodeAtomIndex_add_nodeAtomFrac M p₁.succ,
          nodes_eq_nodeAtomIndex_add_nodeAtomFrac M p₂.succ, hmn]
        linarith [show ((nodeAtomIndex M p₂.succ : ℝ) + nodeAtomFrac M p₂.succ) * atomSpacing N +
            ((-m * (N : ℤ) : ℤ) : ℝ) * atomSpacing N -
            ((nodeAtomIndex M p₁.succ : ℝ) + nodeAtomFrac M p₁.succ) * atomSpacing N =
            ((nodeAtomIndex M p₂.succ : ℝ) - (nodeAtomIndex M p₁.succ : ℝ) +
              ((-m * (N : ℤ) : ℤ) : ℝ) + (nodeAtomFrac M p₂.succ - nodeAtomFrac M p₁.succ)) *
              atomSpacing N by ring, congrArg (· * atomSpacing N)
            (congrArg (· + (nodeAtomFrac M p₂.succ - nodeAtomFrac M p₁.succ)) hmz)]
      rw [hdiff_eq, abs_mul, abs_of_pos hε] at hdist
      exact (mul_le_mul_iff_left₀ hε).mp hdist

private lemma bond_subset_of_no_activeNode {N : ℕ} (M : QCMesh N) (b : Bond N)
    (hno : ∀ (p : Fin M.K) (m : ℤ), isActiveNode M p → M.nodes p.succ + (m : ℝ) ∉ bondIoo b) :
    bondIoo b ⊆ M.atomRegion ∨
      ∃ (k : Fin M.K) (m : ℤ), M.isContinuumElem k ∧
        bondIoo b ⊆ Ioo (M.nodes k.castSucc + (m : ℝ)) (M.nodes k.succ + (m : ℝ)) := by
  let x₀ := (bondLeft b + bondRight b) / 2
  have hx₀_b : x₀ ∈ bondIoo b := by
    have hlt := bondLeft_lt_bondRight b
    rw [bondIoo_def]; exact ⟨by dsimp [x₀]; linarith, by dsimp [x₀]; linarith⟩
  obtain ⟨k, m, hk'⟩ := exists_cell_mem_Ico M x₀
  have hclamp : ∀ {A B : ℝ}, A ≤ x₀ → x₀ < B → A ∉ bondIoo b → B ∉ bondIoo b →
      bondIoo b ⊆ Ioo A B := fun {A B} hAx hxB hAn hBn z hz ↦ by
    rw [bondIoo_def] at hz hx₀_b hAn hBn
    exact ⟨lt_of_le_of_lt (le_of_not_gt fun hgt ↦ hAn ⟨hgt, lt_of_le_of_lt hAx hx₀_b.2⟩) hz.1,
      lt_of_lt_of_le hz.2 (le_of_not_gt fun hgt ↦ hBn ⟨lt_trans hx₀_b.1 hxB, hgt⟩)⟩
  by_cases hck : M.isContinuumElem k
  · right
    refine ⟨k, m, hck, hclamp hk'.1 hk'.2 ?_ (hno k m ((isActiveNode_def M k).mpr (Or.inl hck)))⟩
    by_cases hk0 : k.val = 0
    · let p : Fin M.K := ⟨M.K - 1, by have := M.hK; omega⟩
      rw [show M.nodes k.castSucc + (m : ℝ) = M.nodes p.succ + ((m - 1 : ℤ) : ℝ) by
        rw [show k.castSucc = 0 by ext; simp [hk0],
          show p.succ = Fin.last M.K by ext; simp [p, Fin.val_last]; have := M.hK; omega,
          M.period_eq]; push_cast; ring]
      exact hno p (m - 1) ((isActiveNode_def M p).mpr (Or.inl (isContinuumElem_last M)))
    · let p : Fin M.K := ⟨k.val - 1, by omega⟩
      have hnext : qcNextElem M p = k := by
        rw [qcNextElem_def, dite_eq_left (by dsimp [p]; omega)]; ext; dsimp [p]; omega
      rw [show M.nodes k.castSucc + (m : ℝ) = M.nodes p.succ + (m : ℝ) by
        congr 2; ext; simp [p]; omega]
      exact hno p m ((isActiveNode_def M p).mpr (Or.inr (hnext ▸ hck)))
  · left
    obtain ⟨i, h1i, h2i⟩ := (M.isAtomElem_def k).mp (by
      rw [M.isContinuumElem_def] at hck; exact not_not.mp hck)
    have hLa_le : M.nodes (M.La i) ≤ M.nodes k.castSucc :=
      M.strictMono.monotone (Fin.le_iff_val_le_val.mpr (by simpa using h1i))
    have hRa_ge : M.nodes k.succ ≤ M.nodes (M.Ra i) :=
      M.strictMono.monotone (Fin.le_iff_val_le_val.mpr (by simpa using h2i))
    have hLa_not : M.nodes (M.La i) + (m : ℝ) ∉ bondIoo b := by
      rw [← laNode_succ]
      exact hno (laNode M i) m ((isActiveNode_def M _).mpr
        (Or.inl (((activeNode_trichotomy M (laNode M i)).1.mpr ⟨i, rfl⟩).1)))
    have hRa_not : M.nodes (M.Ra i) + (m : ℝ) ∉ bondIoo b := by
      rw [← raNode_succ]
      exact hno (raNode M i) m ((isActiveNode_def M _).mpr
        (Or.inr (((activeNode_trichotomy M (raNode M i)).2.mpr ⟨i, rfl⟩).2)))
    exact (hclamp (by linarith [hk'.1]) (by linarith [hk'.2]) hLa_not hRa_not).trans
      (atomSubinterval_shift_subset_atomRegion M i m le_rfl le_rfl)

/-- **Master Crossing-Bond Sum Theorem**: any bond functional `Ψ : Bond N → ℝ` vanishing on purely
atomistic bonds and single-element continuum bonds reduces identically to the 3 crossing bonds at
each active node `p ∈ activeNodes M`. -/
theorem sum_bond_eq_sum_crossing {N : ℕ} (M : QCMesh N) (Ψ : Bond N → ℝ)
    (hatom : ∀ b : Bond N, bondIoo b ⊆ M.atomRegion → Ψ b = 0)
    (hcont : ∀ (b : Bond N) (k : Fin M.K) (m : ℤ), M.isContinuumElem k →
      bondIoo b ⊆ Ioo (M.nodes k.castSucc + (m : ℝ)) (M.nodes k.succ + (m : ℝ)) → Ψ b = 0) :
    (∑ b : Bond N, Ψ b) = ∑ p ∈ activeNodes M, ∑ s : Fin 3, Ψ (crossingBond M p s) := by
  classical
  have hN := M.hN; have hε := atomSpacing_pos hN; have hN2 := M.two_le_N
  let P := activeNodes M ×ˢ (Finset.univ : Finset (Fin 3))
  let F : Fin M.K × Fin 3 → Bond N := fun q ↦ crossingBond M q.1 q.2
  have hmem_im : ∀ b : Bond N,
      (∃ p ∈ activeNodes M, ∃ m : ℤ, M.nodes p.succ + (m : ℝ) ∈ bondIoo b) → b ∈ P.image F := by
    rintro b ⟨p, hp, m, hmb⟩
    have hθ := nodeAtomFrac_mem_Ico M p.succ
    have hxp := nodes_eq_nodeAtomIndex_add_nodeAtomFrac M p.succ
    have hmN : (m : ℝ) = ((m * (N : ℤ) : ℤ) : ℝ) * atomSpacing N := by
      push_cast; rw [mul_assoc, mul_atomSpacing_cancel hN, mul_one]
    rw [bondIoo_def, bondLeft_def, bondRight_def, hxp, hmN, ← add_mul] at hmb
    have hlo0 := (mul_lt_mul_iff_left₀ hε).mp hmb.1; have hhi0 := (mul_lt_mul_iff_left₀ hε).mp hmb.2
    push_cast at hlo0 hhi0
    have hlo : (b.idx.val : ℤ) < nodeAtomIndex M p.succ + m * (N : ℤ) + 1 := by
      rw [← Int.cast_lt (R := ℝ)]; push_cast; linarith [hθ.2]
    have hmk : ∀ a isN, a + m * (N : ℤ) = (b.idx.val : ℤ) → b.isNextNearest = isN →
        modAtomBond N hN a isN = b := fun a isN ha hnxt ↦ by
      have hm1 : a % (N : ℤ) = (b.idx.val : ℤ) := by
        have h1 : (a + m * (N : ℤ)) % (N : ℤ) = a % (N : ℤ) := Int.add_mul_emod_self_right a m N
        rw [ha, Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr b.idx.isLt)] at h1
        exact h1.symm
      cases b with | mk idx bN =>
        subst hnxt; simp only [modAtomBond_def, Bond.mk.injEq, and_true]
        ext; dsimp only at hm1 ⊢; omega
    cases hb : b.isNextNearest with
    | false =>
      have hr : (b.range : ℝ) = 1 := by simp [Bond.range_def, hb]
      have h2 : nodeAtomIndex M p.succ + m * (N : ℤ) - 1 < (b.idx.val : ℤ) := by
        rw [← Int.cast_lt (R := ℝ)]; push_cast; linarith [hr ▸ hhi0, hθ.1]
      exact Finset.mem_image.mpr ⟨(p, 0), Finset.mem_product.mpr ⟨hp, Finset.mem_univ _⟩,
        by simp only [F, crossingBond_zero]; exact hmk _ false (by omega) hb⟩
    | true =>
      have hr : (b.range : ℝ) = 2 := by simp [Bond.range_def, hb]
      have h2 : nodeAtomIndex M p.succ + m * (N : ℤ) - 2 < (b.idx.val : ℤ) := by
        rw [← Int.cast_lt (R := ℝ)]; push_cast; linarith [hr ▸ hhi0, hθ.1]
      rcases eq_or_lt_of_le (show nodeAtomIndex M p.succ + m * (N : ℤ) - 1 ≤ (b.idx.val : ℤ)
          by omega) with heq1 | hgt1
      · exact Finset.mem_image.mpr ⟨(p, 1), Finset.mem_product.mpr ⟨hp, Finset.mem_univ _⟩,
          by simp only [F, crossingBond_one]; exact hmk _ true (by omega) hb⟩
      · exact Finset.mem_image.mpr ⟨(p, 2), Finset.mem_product.mpr ⟨hp, Finset.mem_univ _⟩,
          by simp only [F, crossingBond_two]; exact hmk _ true (by omega) hb⟩
  have hinj : Set.InjOn F (P : Set (Fin M.K × Fin 3)) := by
    rintro ⟨p₁, s₁⟩ hp₁ ⟨p₂, s₂⟩ hp₂ heq
    let off : Fin 3 → ℤ := fun s ↦ if s.val = 1 then -1 else 0
    let nxt : Fin 3 → Bool := fun s ↦ decide (s.val ≠ 0)
    have hcb : ∀ (p : Fin M.K) (s : Fin 3), crossingBond M p s =
        modAtomBond N hN (nodeAtomIndex M p.succ + off s) (nxt s) := fun p s ↦ by
      fin_cases s <;> simp [crossingBond_def, modAtomBond_def, off, nxt, sub_eq_add_neg]
    dsimp only [F] at heq; rw [hcb p₁ s₁, hcb p₂ s₂, modAtomBond_def, modAtomBond_def,
      Bond.mk.injEq, Fin.ext_iff] at heq
    obtain ⟨hidx, hnxt⟩ := heq; dsimp only at hidx
    have hmod : (nodeAtomIndex M p₁.succ + off s₁) % (N : ℤ) =
        (nodeAtomIndex M p₂.succ + off s₂) % (N : ℤ) := by
      have := Int.emod_nonneg (nodeAtomIndex M p₁.succ + off s₁) (Nat.cast_ne_zero.mpr hN.ne')
      have := Int.emod_nonneg (nodeAtomIndex M p₂.succ + off s₂) (Nat.cast_ne_zero.mpr hN.ne')
      omega
    rcases activeNode_mod_eq_bounds M ((mem_activeNodes_iff M p₁).mp (Finset.mem_product.mp hp₁).1)
      ((mem_activeNodes_iff M p₂).mp (Finset.mem_product.mp hp₂).1) hmod with
      ⟨rfl, hdvd⟩ | ⟨_, _, _, hbd⟩
    · have hδ0 : off s₁ - off s₂ = 0 := by_contra fun hne ↦ by
        have : -1 ≤ off s₁ - off s₂ ∧ off s₁ - off s₂ ≤ 1 := by
          fin_cases s₁ <;> fin_cases s₂ <;> simp [off]
        have := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Int.natCast_dvd.mp hdvd); omega
      exact Prod.ext rfl (by fin_cases s₁ <;> fin_cases s₂ <;> simp [off, nxt] at hδ0 hnxt ⊢)
    · have hle2 := hbd 2 (fun q₁ q₂ m₁ m₂ hq₁ hq₂ hlt ↦ activeNode_shift_spacing M hq₁ hq₂ hlt)
      have hθ₁ := nodeAtomFrac_mem_Ico M p₁.succ; have hθ₂ := nodeAtomFrac_mem_Ico M p₂.succ
      have hδ_bdd : (-1 : ℝ) ≤ (off s₁ : ℝ) - (off s₂ : ℝ) ∧
          (off s₁ : ℝ) - (off s₂ : ℝ) ≤ 1 := by
        fin_cases s₁ <;> fin_cases s₂ <;> norm_num [off]
      rcases abs_cases ((off s₁ - off s₂ : ℝ) + (nodeAtomFrac M p₂.succ - nodeAtomFrac M p₁.succ))
        with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith [hθ₁.1, hθ₁.2, hθ₂.1, hθ₂.2]
  rw [← Finset.sum_subset (Finset.subset_univ (P.image F)) fun b _ hb ↦ ?_,
    Finset.sum_image hinj, Finset.sum_product]
  rcases bond_subset_of_no_activeNode M b fun p m hp hmem ↦
      hb (hmem_im b ⟨p, (mem_activeNodes_iff M p).mpr hp, m, hmem⟩) with ha | ⟨k, m, hk, hc⟩
  · exact hatom b ha
  · exact hcont b k m hk hc

/-- Three-family split (`La_i`, `Ra_i`, `interiorContNodes`) of `sum_bond_eq_sum_crossing`. -/
theorem sum_bond_eq_sum_crossing_split {N : ℕ} (M : QCMesh N) (Ψ : Bond N → ℝ)
    (hatom : ∀ b : Bond N, bondIoo b ⊆ M.atomRegion → Ψ b = 0)
    (hcont : ∀ (b : Bond N) (k : Fin M.K) (m : ℤ), M.isContinuumElem k →
      bondIoo b ⊆ Ioo (M.nodes k.castSucc + (m : ℝ)) (M.nodes k.succ + (m : ℝ)) → Ψ b = 0) :
    (∑ b : Bond N, Ψ b) =
      (∑ i : Fin M.M, ∑ s : Fin 3, Ψ (crossingBond M (laNode M i) s)) +
      (∑ i : Fin M.M, ∑ s : Fin 3, Ψ (crossingBond M (raNode M i) s)) +
      (∑ p ∈ interiorContNodes M, ∑ s : Fin 3, Ψ (crossingBond M p s)) := by
  rw [sum_bond_eq_sum_crossing M Ψ hatom hcont, sum_activeNodes_eq]

end Papers.arxiv_1112_5480
end
