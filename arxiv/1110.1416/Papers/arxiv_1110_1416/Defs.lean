module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Yuming, "The matrices of argumentation
   frameworks", arXiv:1110.1416 (v2), https://arxiv.org/abs/1110.1416. Original paper copyright
   (c) 2011 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.ExpanderMixing
public import Mathlib.Data.ZMod.Basic

/-!
# Matrices and Block Characterizations of Argumentation Frameworks: Definitions

Core definitions and evaluation API for Dung's abstract argumentation frameworks `F : Digraph α`,
extension-based semantics (stable, admissible, preferred, complete, grounded, ideal, semi-stable,
and eager extensions), the binary adjacency matrix `afMatrix F` over `ZMod 2` (defined via
`Digraph.adjMatrix`), and the principal, complementary, conflict-free (`cf`), stable (`s`),
admissible (`a`), and complete (`c`) submatrix blocks.

## Main declarations

- `IsConflictFree`, `IsDefeated`, `IsDefended`, `IsAcceptable`, `defenseOp`: basic attack, defeat,
  and defense predicates on an argumentation framework `F : Digraph α`.
- `IsStableExtension`, `IsAdmissibleExtension`, `IsPreferredExtension`, `IsCompleteExtension`,
  `IsGroundedExtension`, `IsIdealExtension`, `IsSemiStableExtension`, `IsEagerExtension`:
  extension-based semantics on `F : Digraph α`.
- `afMatrix`, `rowVec`, `colVec`, `principalBlock`, `rectPrincipalBlock`, `complementaryBlock`,
  `submatrixBlock`: the `ZMod 2` matrix of an argumentation framework and its row, column, and
  block operations.
- `cfBlock`, `sBlock`, `aBlock`, `cBlock`: the four extension-characterizing matrix blocks of a
  subset `S : Set α`, together with ordered-index variants `cfBlockSeq`, `sBlockSeq`, `aBlockSeq`,
  and `cBlockSeq`.

## Source correspondence

- Section 2 (`main.tex`, lines 51–114): basic notions (`IsConflictFree`, `IsDefeated`,
  `IsDefended`, `IsAcceptable`) and Definition 1 (`IsStableExtension` through
  `IsEagerExtension`).
- Section 3 (`main.tex`, lines 117–181): row/column notation and Definitions 2–5 (`principalBlock`,
  `rectPrincipalBlock`, `complementaryBlock`, `submatrixBlock`, `afMatrix`).
- Sections 4–7 (`main.tex`, lines 256–470): Definitions 9, 12, 15, and 18 (`cfBlock`, `sBlock`,
  `aBlock`, `cBlock` and their ordered-sequence counterparts).
-/

namespace Papers.arxiv_1110_1416

public section

section ArgumentationSemantics

variable {α : Type*}

/-- A set of arguments `S` is conflict-free in an argumentation framework `F` if no argument in
`S` attacks any argument in `S`. -/
def IsConflictFree (F : Digraph α) (S : Set α) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ¬ F.Adj a b

theorem isConflictFree_def (F : Digraph α) (S : Set α) :
    IsConflictFree F S ↔ ∀ a ∈ S, ∀ b ∈ S, ¬ F.Adj a b := by
  rfl

@[simp]
theorem isConflictFree_iff {F : Digraph α} {S : Set α} :
    IsConflictFree F S ↔ ∀ a ∈ S, ∀ b ∈ S, ¬ F.Adj a b := by
  rfl

/-- An argument `a` is defeated by `S` in `F` if some argument `b ∈ S` attacks `a`. -/
def IsDefeated (F : Digraph α) (S : Set α) (a : α) : Prop :=
  ∃ b ∈ S, F.Adj b a

theorem isDefeated_def (F : Digraph α) (S : Set α) (a : α) :
    IsDefeated F S a ↔ ∃ b ∈ S, F.Adj b a := by
  rfl

@[simp]
theorem isDefeated_iff {F : Digraph α} {S : Set α} {a : α} :
    IsDefeated F S a ↔ ∃ b ∈ S, F.Adj b a := by
  rfl

/-- An argument `a` is defended by `S` in `F` if every attacker `b` of `a` is defeated by `S`. -/
def IsDefended (F : Digraph α) (S : Set α) (a : α) : Prop :=
  ∀ b, F.Adj b a → IsDefeated F S b

theorem isDefended_def (F : Digraph α) (S : Set α) (a : α) :
    IsDefended F S a ↔ ∀ b, F.Adj b a → IsDefeated F S b := by
  rfl

@[simp]
theorem isDefended_iff {F : Digraph α} {S : Set α} {a : α} :
    IsDefended F S a ↔ ∀ b, F.Adj b a → ∃ c ∈ S, F.Adj c b := by
  rfl

/-- An argument `a` is acceptable with respect to `S` in `F` if every attacker `b` of `a` is
attacked by some `c ∈ S`. -/
def IsAcceptable (F : Digraph α) (S : Set α) (a : α) : Prop :=
  ∀ b, F.Adj b a → ∃ c ∈ S, F.Adj c b

theorem isAcceptable_def (F : Digraph α) (S : Set α) (a : α) :
    IsAcceptable F S a ↔ ∀ b, F.Adj b a → ∃ c ∈ S, F.Adj c b := by
  rfl

@[simp]
theorem isAcceptable_iff {F : Digraph α} {S : Set α} {a : α} :
    IsAcceptable F S a ↔ ∀ b, F.Adj b a → ∃ c ∈ S, F.Adj c b := by
  rfl

theorem isDefended_iff_isAcceptable (F : Digraph α) (S : Set α) (a : α) :
    IsDefended F S a ↔ IsAcceptable F S a := by
  rfl

/-- Dung's characteristic (defense) operator assigning to `S` the set of all arguments defended
by `S` in `F`. -/
def defenseOp (F : Digraph α) (S : Set α) : Set α :=
  {a | IsDefended F S a}

theorem defenseOp_def (F : Digraph α) (S : Set α) :
    defenseOp F S = {a | IsDefended F S a} := by
  rfl

@[simp]
theorem mem_defenseOp_iff {F : Digraph α} {S : Set α} {a : α} :
    a ∈ defenseOp F S ↔ IsDefended F S a := by
  rfl

/-- `S` is a stable extension of `F` if `S` is conflict-free and defeats every argument outside
`S`. -/
def IsStableExtension (F : Digraph α) (S : Set α) : Prop :=
  IsConflictFree F S ∧ ∀ a ∉ S, IsDefeated F S a

theorem isStableExtension_def (F : Digraph α) (S : Set α) :
    IsStableExtension F S ↔ IsConflictFree F S ∧ ∀ a ∉ S, IsDefeated F S a := by
  rfl

@[simp]
theorem isStableExtension_iff {F : Digraph α} {S : Set α} :
    IsStableExtension F S ↔ IsConflictFree F S ∧ ∀ a ∉ S, IsDefeated F S a := by
  rfl

/-- `S` is an admissible extension of `F` if `S` is conflict-free and defends every argument in
`S`. -/
def IsAdmissibleExtension (F : Digraph α) (S : Set α) : Prop :=
  IsConflictFree F S ∧ ∀ a ∈ S, IsDefended F S a

theorem isAdmissibleExtension_def (F : Digraph α) (S : Set α) :
    IsAdmissibleExtension F S ↔ IsConflictFree F S ∧ ∀ a ∈ S, IsDefended F S a := by
  rfl

@[simp]
theorem isAdmissibleExtension_iff {F : Digraph α} {S : Set α} :
    IsAdmissibleExtension F S ↔ IsConflictFree F S ∧ ∀ a ∈ S, IsDefended F S a := by
  rfl

/-- `S` is a preferred extension of `F` if `S` is a `⊆`-maximal admissible extension of `F`. -/
def IsPreferredExtension (F : Digraph α) (S : Set α) : Prop :=
  IsAdmissibleExtension F S ∧ ∀ T, IsAdmissibleExtension F T → ¬ (S ⊂ T)

theorem isPreferredExtension_def (F : Digraph α) (S : Set α) :
    IsPreferredExtension F S ↔
      IsAdmissibleExtension F S ∧ ∀ T, IsAdmissibleExtension F T → ¬ (S ⊂ T) := by
  rfl

@[simp]
theorem isPreferredExtension_iff {F : Digraph α} {S : Set α} :
    IsPreferredExtension F S ↔
      IsAdmissibleExtension F S ∧ ∀ T, IsAdmissibleExtension F T → ¬ (S ⊂ T) := by
  rfl

/-- `S` is a complete extension of `F` if `S` is admissible and contains every argument defended
by `S`. -/
def IsCompleteExtension (F : Digraph α) (S : Set α) : Prop :=
  IsAdmissibleExtension F S ∧ ∀ a, IsDefended F S a → a ∈ S

theorem isCompleteExtension_def (F : Digraph α) (S : Set α) :
    IsCompleteExtension F S ↔ IsAdmissibleExtension F S ∧ ∀ a, IsDefended F S a → a ∈ S := by
  rfl

@[simp]
theorem isCompleteExtension_iff {F : Digraph α} {S : Set α} :
    IsCompleteExtension F S ↔ IsAdmissibleExtension F S ∧ ∀ a, IsDefended F S a → a ∈ S := by
  rfl

/-- `S` is a grounded extension of `F` if `S` is a `⊆`-minimal complete extension of `F`. -/
def IsGroundedExtension (F : Digraph α) (S : Set α) : Prop :=
  IsCompleteExtension F S ∧ ∀ T, IsCompleteExtension F T → ¬ (T ⊂ S)

theorem isGroundedExtension_def (F : Digraph α) (S : Set α) :
    IsGroundedExtension F S ↔
      IsCompleteExtension F S ∧ ∀ T, IsCompleteExtension F T → ¬ (T ⊂ S) := by
  rfl

@[simp]
theorem isGroundedExtension_iff {F : Digraph α} {S : Set α} :
    IsGroundedExtension F S ↔
      IsCompleteExtension F S ∧ ∀ T, IsCompleteExtension F T → ¬ (T ⊂ S) := by
  rfl

/-- The intersection of all preferred extensions of `F`. -/
def preferredCap (F : Digraph α) : Set α :=
  ⋂ T ∈ {T | IsPreferredExtension F T}, T

theorem preferredCap_def (F : Digraph α) :
    preferredCap F = ⋂ T ∈ {T | IsPreferredExtension F T}, T := by
  rfl

@[simp]
theorem mem_preferredCap_iff {F : Digraph α} {a : α} :
    a ∈ preferredCap F ↔ ∀ T, IsPreferredExtension F T → a ∈ T := by
  simp [preferredCap]

/-- `S` is an ideal extension of `F` if `S` is a `⊆`-maximal admissible subset of the
intersection of all preferred extensions of `F`. -/
def IsIdealExtension (F : Digraph α) (S : Set α) : Prop :=
  IsAdmissibleExtension F S ∧ S ⊆ preferredCap F ∧
    ∀ U, IsAdmissibleExtension F U → U ⊆ preferredCap F → ¬ (S ⊂ U)

theorem isIdealExtension_def (F : Digraph α) (S : Set α) :
    IsIdealExtension F S ↔
      IsAdmissibleExtension F S ∧ S ⊆ preferredCap F ∧
        ∀ U, IsAdmissibleExtension F U → U ⊆ preferredCap F → ¬ (S ⊂ U) := by
  rfl

@[simp]
theorem isIdealExtension_iff {F : Digraph α} {S : Set α} :
    IsIdealExtension F S ↔
      IsAdmissibleExtension F S ∧ S ⊆ preferredCap F ∧
        ∀ U, IsAdmissibleExtension F U → U ⊆ preferredCap F → ¬ (S ⊂ U) := by
  rfl

/-- The range `U⁺` of a set of arguments `U`, consisting of `U` together with all arguments
defeated by `U`. -/
def rangeSet (F : Digraph α) (U : Set α) : Set α :=
  U ∪ {b | IsDefeated F U b}

theorem rangeSet_def (F : Digraph α) (U : Set α) :
    rangeSet F U = U ∪ {b | IsDefeated F U b} := by
  rfl

@[simp]
theorem mem_rangeSet_iff {F : Digraph α} {U : Set α} {b : α} :
    b ∈ rangeSet F U ↔ b ∈ U ∨ IsDefeated F U b := by
  rfl

/-- `S` is a semi-stable extension of `F` if `S` is admissible and its range `rangeSet F S` is
`⊆`-maximal among ranges of admissible extensions. -/
def IsSemiStableExtension (F : Digraph α) (S : Set α) : Prop :=
  IsAdmissibleExtension F S ∧
    ∀ T, IsAdmissibleExtension F T → ¬ (rangeSet F S ⊂ rangeSet F T)

theorem isSemiStableExtension_def (F : Digraph α) (S : Set α) :
    IsSemiStableExtension F S ↔
      IsAdmissibleExtension F S ∧
        ∀ T, IsAdmissibleExtension F T → ¬ (rangeSet F S ⊂ rangeSet F T) := by
  rfl

@[simp]
theorem isSemiStableExtension_iff {F : Digraph α} {S : Set α} :
    IsSemiStableExtension F S ↔
      IsAdmissibleExtension F S ∧
        ∀ T, IsAdmissibleExtension F T → ¬ (rangeSet F S ⊂ rangeSet F T) := by
  rfl

/-- The intersection of all semi-stable extensions of `F`. -/
def semiStableCap (F : Digraph α) : Set α :=
  ⋂ T ∈ {T | IsSemiStableExtension F T}, T

theorem semiStableCap_def (F : Digraph α) :
    semiStableCap F = ⋂ T ∈ {T | IsSemiStableExtension F T}, T := by
  rfl

@[simp]
theorem mem_semiStableCap_iff {F : Digraph α} {a : α} :
    a ∈ semiStableCap F ↔ ∀ T, IsSemiStableExtension F T → a ∈ T := by
  simp [semiStableCap]

/-- `S` is an eager extension of `F` if `S` is a complete extension contained in the
intersection of all semi-stable extensions and `⊆`-maximal among admissible subsets thereof. -/
def IsEagerExtension (F : Digraph α) (S : Set α) : Prop :=
  IsCompleteExtension F S ∧ S ⊆ semiStableCap F ∧
    ∀ U, IsAdmissibleExtension F U → U ⊆ semiStableCap F → ¬ (S ⊂ U)

theorem isEagerExtension_def (F : Digraph α) (S : Set α) :
    IsEagerExtension F S ↔
      IsCompleteExtension F S ∧ S ⊆ semiStableCap F ∧
        ∀ U, IsAdmissibleExtension F U → U ⊆ semiStableCap F → ¬ (S ⊂ U) := by
  rfl

@[simp]
theorem isEagerExtension_iff {F : Digraph α} {S : Set α} :
    IsEagerExtension F S ↔
      IsCompleteExtension F S ∧ S ⊆ semiStableCap F ∧
        ∀ U, IsAdmissibleExtension F U → U ⊆ semiStableCap F → ¬ (S ⊂ U) := by
  rfl

end ArgumentationSemantics

section MatrixBlocks

variable {m n R : Type*}

/-- The `i`-th row vector `M_{i, *}` of a matrix `M`. -/
def rowVec (M : Matrix m n R) (i : m) : n → R :=
  fun j ↦ M i j

theorem rowVec_def (M : Matrix m n R) (i : m) :
    rowVec M i = fun j ↦ M i j := by
  rfl

@[simp]
theorem rowVec_apply (M : Matrix m n R) (i : m) (j : n) :
    rowVec M i j = M i j := by
  rfl

/-- The `j`-th column vector `M_{*, j}` of a matrix `M`. -/
def colVec (M : Matrix m n R) (j : n) : m → R :=
  fun i ↦ M i j

theorem colVec_def (M : Matrix m n R) (j : n) :
    colVec M j = fun i ↦ M i j := by
  rfl

@[simp]
theorem colVec_apply (M : Matrix m n R) (j : n) (i : m) :
    colVec M j i = M i j := by
  rfl

theorem rowVec_eq_zero_iff [Zero R] (M : Matrix m n R) (i : m) :
    rowVec M i = 0 ↔ ∀ j, M i j = 0 :=
  funext_iff

theorem rowVec_ne_zero_iff [Zero R] (M : Matrix m n R) (i : m) :
    rowVec M i ≠ 0 ↔ ∃ j, M i j ≠ 0 := by
  simp [rowVec_eq_zero_iff]

theorem colVec_eq_zero_iff [Zero R] (M : Matrix m n R) (j : n) :
    colVec M j = 0 ↔ ∀ i, M i j = 0 :=
  funext_iff

theorem colVec_ne_zero_iff [Zero R] (M : Matrix m n R) (j : n) :
    colVec M j ≠ 0 ↔ ∃ i, M i j ≠ 0 := by
  simp [colVec_eq_zero_iff]

/-- The `k × h` block `M^{j₁,…,j_h}_{i₁,…,i_k}` of `M` selected by row indices `rows` and
column indices `cols`. -/
def submatrixBlock (M : Matrix m n R) {k h : ℕ} (rows : Fin k → m) (cols : Fin h → n) :
    Matrix (Fin k) (Fin h) R :=
  M.submatrix rows cols

theorem submatrixBlock_def (M : Matrix m n R) {k h : ℕ} (rows : Fin k → m) (cols : Fin h → n) :
    submatrixBlock M rows cols = M.submatrix rows cols := by
  rfl

@[simp]
theorem submatrixBlock_apply (M : Matrix m n R) {k h : ℕ} (rows : Fin k → m) (cols : Fin h → n)
    (r : Fin k) (c : Fin h) :
    submatrixBlock M rows cols r c = M (rows r) (cols c) := by
  rfl

/-- The principal block `M^{i₁,…,i_k}_{i₁,…,i_k}` of order `k` of a square matrix `M` determined
by a common index family `idx : Fin k → m` (injective when choosing `k` distinct rows and
columns). -/
def principalBlock (M : Matrix m m R) {k : ℕ} (idx : Fin k → m) :
    Matrix (Fin k) (Fin k) R :=
  M.submatrix idx idx

theorem principalBlock_def (M : Matrix m m R) {k : ℕ} (idx : Fin k → m) :
    principalBlock M idx = M.submatrix idx idx := by
  rfl

@[simp]
theorem principalBlock_apply (M : Matrix m m R) {k : ℕ} (idx : Fin k → m)
    (r c : Fin k) :
    principalBlock M idx r c = M (idx r) (idx c) := by
  rfl

/-- The rectangular principal block of order `k ≤ min n m` of an `n × m` matrix `M`, formed by
selecting rows `idx` and columns `idx` (`Definition 2`). -/
def rectPrincipalBlock {n m : ℕ} (M : Matrix (Fin n) (Fin m) R) {k : ℕ}
    (idx : Fin k → Fin (min n m)) : Matrix (Fin k) (Fin k) R :=
  M.submatrix (Fin.castLE (min_le_left n m) ∘ idx) (Fin.castLE (min_le_right n m) ∘ idx)

theorem rectPrincipalBlock_def {n m : ℕ} (M : Matrix (Fin n) (Fin m) R) {k : ℕ}
    (idx : Fin k → Fin (min n m)) :
    rectPrincipalBlock M idx =
      M.submatrix (Fin.castLE (min_le_left n m) ∘ idx) (Fin.castLE (min_le_right n m) ∘ idx) := by
  rfl

@[simp]
theorem rectPrincipalBlock_apply {n m : ℕ} (M : Matrix (Fin n) (Fin m) R) {k : ℕ}
    (idx : Fin k → Fin (min n m)) (r c : Fin k) :
    rectPrincipalBlock M idx r c =
      M (Fin.castLE (min_le_left n m) (idx r)) (Fin.castLE (min_le_right n m) (idx c)) := by
  rfl

/-- The complementary block obtained from `M` by deleting the row set `I` and column set `J`. -/
def complementaryBlock (M : Matrix m n R) (I : Set m) (J : Set n) :
    Matrix (↥Iᶜ) (↥Jᶜ) R :=
  M.submatrix Subtype.val Subtype.val

theorem complementaryBlock_def (M : Matrix m n R) (I : Set m) (J : Set n) :
    complementaryBlock M I J = M.submatrix Subtype.val Subtype.val := by
  rfl

@[simp]
theorem complementaryBlock_apply (M : Matrix m n R) (I : Set m) (J : Set n)
    (r : ↥Iᶜ) (c : ↥Jᶜ) :
    complementaryBlock M I J r c = M r.1 c.1 := by
  rfl

end MatrixBlocks

section AFMatrices

variable {α : Type*}

/-- The Boolean matrix `M(F)` over `ZMod 2` of an argumentation framework `F : Digraph α`,
defined as the canonical digraph adjacency matrix `F.adjMatrix (ZMod 2)` with `(i, j)`-entry `1`
iff `F.Adj i j` and `0` otherwise. -/
noncomputable def afMatrix (F : Digraph α) : Matrix α α (ZMod 2) :=
  F.adjMatrix (ZMod 2)

theorem afMatrix_def (F : Digraph α) :
    afMatrix F = F.adjMatrix (ZMod 2) := by
  rfl

@[simp]
theorem afMatrix_apply (F : Digraph α) [DecidableRel F.Adj] (i j : α) :
    afMatrix F i j = if F.Adj i j then 1 else 0 :=
  Digraph.adjMatrix_apply F (ZMod 2) i j

theorem afMatrix_eq_one_iff (F : Digraph α) (i j : α) :
    afMatrix F i j = 1 ↔ F.Adj i j := by
  classical
  simp only [afMatrix_apply]
  split_ifs with h <;> simp [h]

theorem afMatrix_eq_zero_iff (F : Digraph α) (i j : α) :
    afMatrix F i j = 0 ↔ ¬ F.Adj i j := by
  classical
  simp only [afMatrix_apply]
  split_ifs with h <;> simp [h]

theorem afMatrix_ne_zero_iff (F : Digraph α) (i j : α) :
    afMatrix F i j ≠ 0 ↔ F.Adj i j := by
  rw [ne_eq, afMatrix_eq_zero_iff, not_not]

/-- The conflict-free block (`cf`-block) `M^{cf}` of `S` in `M(F)`, consisting of rows in `S`
and columns in `S`. -/
noncomputable def cfBlock (F : Digraph α) (S : Set α) :
    Matrix S S (ZMod 2) :=
  (afMatrix F).submatrix Subtype.val Subtype.val

theorem cfBlock_def (F : Digraph α) (S : Set α) :
    cfBlock F S = (afMatrix F).submatrix Subtype.val Subtype.val := by
  rfl

@[simp]
theorem cfBlock_apply (F : Digraph α) (S : Set α) (r c : S) :
    cfBlock F S r c = afMatrix F r.1 c.1 := by
  rfl

/-- The stable block (`s`-block) `M^{s}` of `S` in `M(F)`, consisting of rows in `S` and
columns in `Sᶜ`. -/
noncomputable def sBlock (F : Digraph α) (S : Set α) :
    Matrix S (↥Sᶜ) (ZMod 2) :=
  (afMatrix F).submatrix Subtype.val Subtype.val

theorem sBlock_def (F : Digraph α) (S : Set α) :
    sBlock F S = (afMatrix F).submatrix Subtype.val Subtype.val := by
  rfl

@[simp]
theorem sBlock_apply (F : Digraph α) (S : Set α) (r : S) (c : ↥Sᶜ) :
    sBlock F S r c = afMatrix F r.1 c.1 := by
  rfl

/-- The admissible block (`a`-block) `M^{a}` of `S` in `M(F)`, consisting of rows in `Sᶜ` and
columns in `S`. -/
noncomputable def aBlock (F : Digraph α) (S : Set α) :
    Matrix (↥Sᶜ) S (ZMod 2) :=
  (afMatrix F).submatrix Subtype.val Subtype.val

theorem aBlock_def (F : Digraph α) (S : Set α) :
    aBlock F S = (afMatrix F).submatrix Subtype.val Subtype.val := by
  rfl

@[simp]
theorem aBlock_apply (F : Digraph α) (S : Set α) (r : ↥Sᶜ) (c : S) :
    aBlock F S r c = afMatrix F r.1 c.1 := by
  rfl

/-- The complete block (`c`-block) `M^{c}` of `S` in `M(F)`, consisting of rows in `Sᶜ` and
columns in `Sᶜ`. -/
noncomputable def cBlock (F : Digraph α) (S : Set α) :
    Matrix (↥Sᶜ) (↥Sᶜ) (ZMod 2) :=
  (afMatrix F).submatrix Subtype.val Subtype.val

theorem cBlock_def (F : Digraph α) (S : Set α) :
    cBlock F S = (afMatrix F).submatrix Subtype.val Subtype.val := by
  rfl

@[simp]
theorem cBlock_apply (F : Digraph α) (S : Set α) (r c : ↥Sᶜ) :
    cBlock F S r c = afMatrix F r.1 c.1 := by
  rfl

/-- Canonical equivalence between the double complement subtype `↥(Sᶜ)ᶜ` and `S`. -/
def complComplEquiv (S : Set α) : (↥(Sᶜ)ᶜ) ≃ S where
  toFun x := ⟨x.1, not_not.mp x.2⟩
  invFun x := ⟨x.1, not_not.mpr x.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- The `a`-block of `S` is the complementary block obtained by deleting rows `S` and columns
`Sᶜ` from `M(F)`. -/
theorem aBlock_eq_complementary_sBlock (F : Digraph α) (S : Set α) :
    aBlock F S = (complementaryBlock (afMatrix F) S Sᶜ).submatrix id (complComplEquiv S).symm := by
  ext r c
  rfl

/-- The `c`-block of `S` is the complementary block of the `cf`-block of `S` in `M(F)`. -/
theorem cBlock_eq_complementary_cfBlock (F : Digraph α) (S : Set α) :
    cBlock F S = complementaryBlock (afMatrix F) S S := by
  rfl

/-- The ordered-sequence `cf`-block `M^{i₁,…,i_k}_{i₁,…,i_k}` for an enumeration `sIdx` of
`S`. -/
noncomputable def cfBlockSeq (F : Digraph α) {k : ℕ} (sIdx : Fin k → α) :
    Matrix (Fin k) (Fin k) (ZMod 2) :=
  submatrixBlock (afMatrix F) sIdx sIdx

theorem cfBlockSeq_def (F : Digraph α) {k : ℕ} (sIdx : Fin k → α) :
    cfBlockSeq F sIdx = submatrixBlock (afMatrix F) sIdx sIdx := by
  rfl

theorem cfBlockSeq_eq_principalBlock (F : Digraph α) {k : ℕ} (sIdx : Fin k → α) :
    cfBlockSeq F sIdx = principalBlock (afMatrix F) sIdx := by
  rfl

@[simp]
theorem cfBlockSeq_apply (F : Digraph α) {k : ℕ} (sIdx : Fin k → α)
    (r c : Fin k) :
    cfBlockSeq F sIdx r c = afMatrix F (sIdx r) (sIdx c) := by
  rfl

/-- The ordered-sequence `s`-block `M^{i₁,…,i_k}_{j₁,…,j_h}` for enumerations `sIdx` of `S`
and `cIdx` of `Sᶜ`. -/
noncomputable def sBlockSeq (F : Digraph α) {k h : ℕ}
    (sIdx : Fin k → α) (cIdx : Fin h → α) :
    Matrix (Fin k) (Fin h) (ZMod 2) :=
  submatrixBlock (afMatrix F) sIdx cIdx

theorem sBlockSeq_def (F : Digraph α) {k h : ℕ}
    (sIdx : Fin k → α) (cIdx : Fin h → α) :
    sBlockSeq F sIdx cIdx = submatrixBlock (afMatrix F) sIdx cIdx := by
  rfl

@[simp]
theorem sBlockSeq_apply (F : Digraph α) {k h : ℕ}
    (sIdx : Fin k → α) (cIdx : Fin h → α) (r : Fin k) (c : Fin h) :
    sBlockSeq F sIdx cIdx r c = afMatrix F (sIdx r) (cIdx c) := by
  rfl

/-- The ordered-sequence `a`-block `M^{j₁,…,j_h}_{i₁,…,i_k}` for enumerations `cIdx` of `Sᶜ`
and `sIdx` of `S`. -/
noncomputable def aBlockSeq (F : Digraph α) {h k : ℕ}
    (cIdx : Fin h → α) (sIdx : Fin k → α) :
    Matrix (Fin h) (Fin k) (ZMod 2) :=
  submatrixBlock (afMatrix F) cIdx sIdx

theorem aBlockSeq_def (F : Digraph α) {h k : ℕ}
    (cIdx : Fin h → α) (sIdx : Fin k → α) :
    aBlockSeq F cIdx sIdx = submatrixBlock (afMatrix F) cIdx sIdx := by
  rfl

@[simp]
theorem aBlockSeq_apply (F : Digraph α) {h k : ℕ}
    (cIdx : Fin h → α) (sIdx : Fin k → α) (r : Fin h) (c : Fin k) :
    aBlockSeq F cIdx sIdx r c = afMatrix F (cIdx r) (sIdx c) := by
  rfl

/-- The ordered-sequence `c`-block `M^{j₁,…,j_h}_{j₁,…,j_h}` for an enumeration `cIdx` of
`Sᶜ`. -/
noncomputable def cBlockSeq (F : Digraph α) {h : ℕ} (cIdx : Fin h → α) :
    Matrix (Fin h) (Fin h) (ZMod 2) :=
  submatrixBlock (afMatrix F) cIdx cIdx

theorem cBlockSeq_def (F : Digraph α) {h : ℕ} (cIdx : Fin h → α) :
    cBlockSeq F cIdx = submatrixBlock (afMatrix F) cIdx cIdx := by
  rfl

@[simp]
theorem cBlockSeq_apply (F : Digraph α) {h : ℕ} (cIdx : Fin h → α)
    (r c : Fin h) :
    cBlockSeq F cIdx r c = afMatrix F (cIdx r) (cIdx c) := by
  rfl

end AFMatrices

end

end Papers.arxiv_1110_1416
