module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenyan Xu, Sanyang Liu, "Soundness and
   completeness of the cirquent calculus system CL6 for computability logic", arXiv:1106.2272,
   https://arxiv.org/abs/1106.2272. Original paper copyright (c) 2011 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1106_2272.BinaryTautologyForward
public import Papers.arxiv_1106_2272.LiteralDecomposition
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic

/-!
# Lemma 7: Characterization of CL6 Provability via Binary Tautologies

This module completes the proof of **Lemma 7** (`main.tex:401-662`) of Wenyan Xu and Sanyang Liu,
*Soundness and completeness of the cirquent calculus system CL6 for computability logic*
(`arXiv:1106.2272`), combining the forward direction (`BinaryTautologyForward`) with Stages 1–4
(`LiteralDecomposition`) and Stage 5 (partitioning minimal literal ogroups into axioms and mix).

## Main results

- `Papers.arxiv_1106_2272.CL6.provable_of_binaryTautology`: every binary tautology is
  provable in **CL6**.
- `Papers.arxiv_1106_2272.CL6.lemma_7`: a cirquent is provable in **CL6** if and only if it
  is an instance of a binary tautology (`main.tex:401-662`).
- `Papers.arxiv_1106_2272.CL6.cl6_not_provable_gen_contraction`: **CL6** does not prove
  `P → P ∧ P` for a general atom `P` (`main.tex:330-332`).
-/

public section

namespace Papers.arxiv_1106_2272

namespace CL6

universe u v

variable {Gen : Type u} {Elem : Type v}

/-! ### Stage 5: Partitioning minimal literal ogroups into axioms via Exchange and Mix -/

private def swapPoolAdj (C : Cirquent Gen Elem) (j : ℕ) (hj : j + 1 < C.pool.length) :
    Cirquent Gen Elem where
  pool := C.pool.take j ++ [C.pool[j + 1]'hj, C.pool[j]'(Nat.lt_of_succ_lt hj)] ++
    C.pool.drop (j + 2)
  groups := C.groups.map (Finset.image (swapAdjNat j))
  groups_subset g' hg' k hk := by
    rw [List.mem_map] at hg'
    rcases hg' with ⟨g, hg, rfl⟩
    rw [Finset.mem_image] at hk
    rcases hk with ⟨m, hm, rfl⟩
    have hlen : (C.pool.take j ++ [C.pool[j + 1]'hj, C.pool[j]'(Nat.lt_of_succ_lt hj)] ++
        C.pool.drop (j + 2)).length = C.pool.length := by
      simp [List.length_take_of_le (Nat.le_of_lt (Nat.lt_of_succ_lt hj))]
      omega
    rw [hlen]
    exact swapAdjNat_lt hj (C.groups_subset g hg m hm)

private theorem poolExchange_swapPoolAdj_symm (C : Cirquent Gen Elem) {j : ℕ}
    (hj : j + 1 < C.pool.length) : PoolExchangeStep (swapPoolAdj C j hj) C := by
  rw [poolExchangeStep_iff]
  have hprelen : (C.pool.take j).length = j :=
    List.length_take_of_le (Nat.le_of_lt (Nat.lt_of_succ_lt hj))
  refine ⟨C.pool.take j, C.pool.drop (j + 2), C.pool[j + 1]'hj,
    C.pool[j]'(Nat.lt_of_succ_lt hj), rfl, ?_, ?_⟩
  · have h1 := (List.take_append_drop j C.pool).symm
    rw [List.drop_eq_getElem_cons (Nat.lt_of_succ_lt hj), List.drop_eq_getElem_cons hj] at h1
    rw [List.append_assoc, List.cons_append, List.cons_append, List.nil_append]
    exact h1
  · simp only [swapPoolAdj, List.map_map, hprelen]
    symm
    conv_rhs => rw [← List.map_id C.groups]
    apply List.map_congr_left
    intro g _
    simp only [Function.comp_apply, id_eq, Finset.image_image]
    have hinv : swapAdjNat j ∘ swapAdjNat j = id := funext (swapAdjNat_invol j)
    simp [hinv]

/-- Stage 5 invariant: `C.groups` is a pairwise disjoint partition of `{0, ..., C.pool.length - 1}`
into minimal tautological literal groups. -/
private def IsLitPartition (C : Cirquent Gen Elem) : Prop :=
  (∀ g ∈ C.groups, IsMinLitGroup C g) ∧
  (∀ i < C.pool.length, IsHoused C i) ∧
  C.groups.Pairwise Disjoint

private theorem isLitPartition_swapPoolAdj {C : Cirquent Gen Elem}
    (hpart : IsLitPartition C) {j : ℕ} (hj : j + 1 < C.pool.length) :
    IsLitPartition (swapPoolAdj C j hj) := by
  have hlen : (swapPoolAdj C j hj).pool.length = C.pool.length := by
    simp [swapPoolAdj, List.length_take_of_le (Nat.le_of_lt (Nat.lt_of_succ_lt hj))]
    omega
  have hprelen : (C.pool.take j).length = j :=
    List.length_take_of_le (Nat.le_of_lt (Nat.lt_of_succ_lt hj))
  have hCp : C.pool = C.pool.take j ++
      [C.pool[j]'(Nat.lt_of_succ_lt hj), C.pool[j + 1]'hj] ++ C.pool.drop (j + 2) := by
    have h1 := (List.take_append_drop j C.pool).symm
    rw [List.drop_eq_getElem_cons (Nat.lt_of_succ_lt hj), List.drop_eq_getElem_cons hj] at h1
    rw [List.append_assoc, List.cons_append, List.cons_append, List.nil_append]
    exact h1
  have hget : ∀ k (hk : k < C.pool.length),
      (swapPoolAdj C j hj).pool[swapAdjNat j k]'(hlen ▸ swapAdjNat_lt hj hk) =
        C.pool[k]'hk := by
    intro k hk
    have h1 := getElem_swapAdj (C.pool.take j) (C.pool.drop (j + 2))
      (C.pool[j]'(Nat.lt_of_succ_lt hj)) (C.pool[j + 1]'hj) (hCp ▸ hk)
    have h2 : (C.pool.take j ++ [C.pool[j]'(Nat.lt_of_succ_lt hj), C.pool[j + 1]'hj] ++
        C.pool.drop (j + 2))[k]'(hCp ▸ hk) = C.pool[k]'hk := by
      congr 1; exact hCp.symm
    rw [h2] at h1
    rw [← h1]
    simp only [swapPoolAdj, hprelen]
  have hinj : Function.Injective (swapAdjNat j) :=
    Function.Involutive.injective (swapAdjNat_invol j)
  refine ⟨?_, ?_, ?_⟩
  · intro g' hg'
    rw [isMinLitGroup_iff]
    simp only [swapPoolAdj, List.mem_map] at hg'
    rcases hg' with ⟨g, hg, rfl⟩
    have hmin := (isMinLitGroup_iff C g).mp (hpart.1 g hg)
    rcases hmin with ⟨a, ha, rfl, htop⟩ | ⟨a, b, hne, ha, hb, rfl, hnl, hneg⟩
    · left
      exact ⟨swapAdjNat j a, hlen ▸ swapAdjNat_lt hj ha, by simp,
        by rw [hget a ha, htop]⟩
    · right
      refine ⟨swapAdjNat j a, swapAdjNat j b, fun h ↦ hne (hinj h),
        hlen ▸ swapAdjNat_lt hj ha, hlen ▸ swapAdjNat_lt hj hb, by simp, ?_, ?_⟩
      · rw [hget a ha]; exact hnl
      · rw [hget a ha, hget b hb]; exact hneg
  · intro k hk
    rw [isHoused_iff]
    have hk' : swapAdjNat j k < C.pool.length := swapAdjNat_lt hj (hlen ▸ hk)
    rcases (isHoused_iff C _).mp (hpart.2.1 (swapAdjNat j k) hk') with ⟨g, hg, hmem⟩
    refine ⟨g.image (swapAdjNat j), List.mem_map_of_mem hg, ?_⟩
    exact Finset.mem_image.mpr ⟨swapAdjNat j k, hmem, swapAdjNat_invol j k⟩
  · simp only [swapPoolAdj, List.pairwise_map]
    refine hpart.2.2.imp ?_
    intro g₁ g₂ hdisj
    rw [Finset.disjoint_left] at hdisj ⊢
    intro x hx₁ hx₂
    rw [Finset.mem_image] at hx₁ hx₂
    rcases hx₁ with ⟨a, ha, rfl⟩
    rcases hx₂ with ⟨b, hb, heq⟩
    exact hdisj ha (hinj heq ▸ hb)

/-- Move pool index `i` to position `target ≤ i` via `i - target` adjacent pool swaps. -/
private theorem swapPool_move_left (C : Cirquent Gen Elem) (hpart : IsLitPartition C)
    (target i : ℕ) (htle : target ≤ i) (hi : i < C.pool.length) :
    ∃ (C' : Cirquent Gen Elem) (hpl : C'.pool.length = C.pool.length)
      (hgl : C'.groups.length = C.groups.length),
      IsLitPartition C' ∧
      (∀ g ∈ C.groups, g.image (fun k ↦
        if k < target then k
        else if k = i then target
        else if k < i then k + 1
        else k) ∈ C'.groups) ∧
      (∀ idx (hidx : idx < C.groups.length),
        C'.groups[idx]'(hgl ▸ hidx) =
          (C.groups[idx]'hidx).image (fun k ↦
            if k < target then k
            else if k = i then target
            else if k < i then k + 1
            else k)) ∧
      (C'.pool[target]'(by omega) = C.pool[i]'hi) ∧
      (∀ k (hk : k < target), C'.pool[k]'(by omega) = C.pool[k]'(by omega)) ∧
      (Provable C' → Provable C) := by
  obtain ⟨d, rfl⟩ : ∃ d, i = target + d := ⟨i - target, by omega⟩
  induction d generalizing C with
  | zero =>
      refine ⟨C, rfl, rfl, hpart, ?_, ?_, by simp, fun _ _ ↦ rfl, id⟩
      · intro g hg
        have hf : (fun k ↦ if k < target then k else if k = target + 0 then target
            else if k < target + 0 then k + 1 else k) = id := by
          funext k; simp only [id_eq]; split_ifs <;> omega
        rw [hf]; simpa using hg
      · intro idx hidx
        have hf : (fun k ↦ if k < target then k else if k = target + 0 then target
            else if k < target + 0 then k + 1 else k) = id := by
          funext k; simp only [id_eq]; split_ifs <;> omega
        rw [hf]; simp
  | succ d' ih =>
      have hj : target + d' + 1 < C.pool.length := hi
      let C₁ := swapPoolAdj C (target + d') hj
      have hlen₁ : C₁.pool.length = C.pool.length := by
        simp [C₁, swapPoolAdj, List.length_take_of_le (Nat.le_of_lt (Nat.lt_of_succ_lt hj))]
        omega
      have hpart₁ := isLitPartition_swapPoolAdj hpart hj
      have hC₁_at : C₁.pool[target + d']'(by omega) = C.pool[target + (d' + 1)]'hi := by
        have hprelen : (C.pool.take (target + d')).length = target + d' :=
          List.length_take_of_le (Nat.le_of_lt (Nat.lt_of_succ_lt hj))
        simp only [C₁, swapPoolAdj]
        rw [List.getElem_append_left (by simp [hprelen]),
          List.getElem_append_right (by omega)]
        simp [hprelen, Nat.add_assoc]
      have hC₁_lt : ∀ k (hk : k < target), C₁.pool[k]'(by omega) = C.pool[k]'(by omega) := by
        intro k hk
        have hprelen : (C.pool.take (target + d')).length = target + d' :=
          List.length_take_of_le (Nat.le_of_lt (Nat.lt_of_succ_lt hj))
        simp [C₁, swapPoolAdj,
          List.getElem_append_left (by omega : k < (C.pool.take (target + d')).length)]
      obtain ⟨C', hlen', hglen', hpart', _, hgrp', hpool_t, hpool_lt, hprov⟩ :=
        ih C₁ hpart₁ (by omega) (by omega)
      have hcomp : ∀ k,
          (fun m ↦ if m < target then m else if m = target + d' then target
            else if m < target + d' then m + 1 else m) (swapAdjNat (target + d') k) =
          (if k < target then k else if k = target + (d' + 1) then target
            else if k < target + (d' + 1) then k + 1 else k) := by
        intro k
        rw [swapAdjNat_apply]
        dsimp only
        split_ifs <;> omega
      refine ⟨C', by omega, by simpa [C₁, swapPoolAdj] using hglen', hpart',
        ?_, ?_, ?_, ?_, ?_⟩
      · intro g hg
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hg
        have hidx₁ : idx < C₁.groups.length := by simpa [C₁, swapPoolAdj] using hidx
        have h := hgrp' idx hidx₁
        rw [show C₁.groups[idx]'hidx₁ = (C.groups[idx]'hidx).image (swapAdjNat (target + d')) by
          simp [C₁, swapPoolAdj]] at h
        rw [Finset.image_image] at h
        have hfun : (fun m ↦ if m < target then m else if m = target + d' then target
            else if m < target + d' then m + 1 else m) ∘ swapAdjNat (target + d') =
            fun k ↦ if k < target then k else if k = target + (d' + 1) then target
            else if k < target + (d' + 1) then k + 1 else k := funext hcomp
        rw [hfun] at h
        rw [← h]
        exact List.getElem_mem _
      · intro idx hidx
        have hidx₁ : idx < C₁.groups.length := by simpa [C₁, swapPoolAdj] using hidx
        have h := hgrp' idx hidx₁
        rw [show C₁.groups[idx]'hidx₁ = (C.groups[idx]'hidx).image (swapAdjNat (target + d')) by
          simp [C₁, swapPoolAdj]] at h
        rw [Finset.image_image] at h
        have hfun : (fun m ↦ if m < target then m else if m = target + d' then target
            else if m < target + d' then m + 1 else m) ∘ swapAdjNat (target + d') =
            fun k ↦ if k < target then k else if k = target + (d' + 1) then target
            else if k < target + (d' + 1) then k + 1 else k := funext hcomp
        simpa [hfun] using h
      · rw [hpool_t, hC₁_at]
      · intro k hk
        rw [hpool_lt k hk, hC₁_lt k hk]
      · intro hPC'
        exact Provable.exchange ((exchangeStep_iff _ _).mpr
          (Or.inl (poolExchange_swapPoolAdj_symm C hj))) (hprov hPC')

/-- Stage 5: Every literal partition is provable in `(AME)`. -/
private theorem provable_of_isLitPartition {C : Cirquent Gen Elem}
    (hpart : IsLitPartition C) : Provable C := by
  suffices ∀ n (A : Cirquent Gen Elem), A.groups.length = n → IsLitPartition A → Provable A from
    this C.groups.length C rfl hpart
  intro n
  induction n with
  | zero =>
      intro A hlen hA
      have hg : A.groups = [] := List.eq_nil_of_length_eq_zero hlen
      have hp : A.pool = [] := by
        cases hAp : A.pool with
        | nil => rfl
        | cons F rest =>
            rcases (isHoused_iff A 0).mp (hA.2.1 0 (by simp [hAp])) with ⟨g, hgm, _⟩
            rw [hg] at hgm
            cases hgm
      have heq : A = Cirquent.empty := Cirquent.ext (by simpa using hp) (by simpa using hg)
      rw [heq]
      exact Provable.axiom_empty
  | succ m ih =>
      intro A hlen hA
      cases hAg : A.groups with
      | nil => simp [hAg] at hlen
      | cons g rest =>
          have hrest_len : rest.length = m := by simpa [hAg] using hlen
          rcases (isMinLitGroup_iff A g).mp (hA.1 g (by simp [hAg])) with
              ⟨i, hi, rfl, htop⟩ | ⟨i, j, hne, hi, hj, rfl, hnl, hneg⟩
          · -- Move index `i` to position `0`, then split off `axiomTop`.
            obtain ⟨A₁, hlen₁, hglen₁, hpart₁, _, hgrp₁, hpool0, _, hprov₁⟩ :=
              swapPool_move_left A hA 0 i (Nat.zero_le i) hi
            apply hprov₁
            cases hA₁g : A₁.groups with
            | nil => simp [hA₁g, hAg] at hglen₁
            | cons g₁ rest₁ =>
                have hg₁ : g₁ = {0} := by
                  have h0 := hgrp₁ 0 (by simp [hAg])
                  simp only [hA₁g, hAg, List.getElem_cons_zero] at h0
                  simpa using h0
                subst hg₁
                have hrest₁_len : rest₁.length = m := by
                  simp [hA₁g, hAg] at hglen₁; omega
                have hA₁p_pos : 0 < A₁.pool.length := by omega
                have hA₁p0 : A₁.pool[0]'hA₁p_pos = .top := by rw [hpool0, htop]
                have hdisj : ∀ g' ∈ rest₁, 0 ∉ g' := by
                  have hp := hpart₁.2.2
                  rw [hA₁g, List.pairwise_cons] at hp
                  intro g' hg' h0
                  exact Finset.disjoint_left.mp (hp.1 g' hg')
                    (Finset.mem_singleton_self 0) h0
                let A_rest : Cirquent Gen Elem :=
                  ⟨A₁.pool.drop 1, rest₁.map (Finset.image (· - 1)), by
                    intro g' hg' k hk
                    rw [List.mem_map] at hg'; rcases hg' with ⟨g₀, hg₀, rfl⟩
                    rw [Finset.mem_image] at hk; rcases hk with ⟨x, hx, rfl⟩
                    have hx0 : x ≠ 0 := fun h ↦ hdisj g₀ hg₀ (h ▸ hx)
                    have hxlt := A₁.groups_subset g₀ (by simp [hA₁g, hg₀]) x hx
                    simp only [List.length_drop]; omega⟩
                have hmix_eq : Cirquent.axiomTop.mix A_rest = A₁ := by
                  refine Cirquent.ext ?_ ?_
                  · simp only [Cirquent.mix_pool, Cirquent.axiomTop_pool, A_rest]
                    cases hp1 : A₁.pool with
                    | nil => simp [hp1] at hA₁p_pos
                    | cons hd tl =>
                        have : hd = .top := by simpa [hp1] using hA₁p0
                        simp [this]
                  · simp only [Cirquent.mix_groups, Cirquent.axiomTop_groups,
                      Cirquent.axiomTop_pool, List.length_singleton, A_rest, hA₁g,
                      List.cons_append, List.nil_append, List.map_map, List.cons.injEq,
                      true_and]
                    conv_rhs => rw [← List.map_id rest₁]
                    apply List.map_congr_left
                    intro g₀ hg₀
                    ext x
                    simp only [Function.comp_apply, id_eq, Finset.mem_image]
                    constructor
                    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
                      have hy0 : y ≠ 0 := fun h ↦ hdisj g₀ hg₀ (h ▸ hy)
                      have : y - 1 + 1 = y := by omega
                      rwa [this]
                    · intro hx
                      have hx0 : x ≠ 0 := fun h ↦ hdisj g₀ hg₀ (h ▸ hx)
                      exact ⟨x - 1, ⟨x, hx, rfl⟩, by omega⟩
                have hpart_rest : IsLitPartition A_rest := by
                  have hget_rest : ∀ x (hx : x < A₁.pool.length) (hx0 : x ≠ 0),
                      A_rest.pool[x - 1]'(by simp [A_rest]; omega) = A₁.pool[x]'hx := by
                    intro x hx hx0
                    simp only [A_rest, List.getElem_drop]
                    congr 1; omega
                  refine ⟨?_, ?_, ?_⟩
                  · intro g' hg'
                    rw [isMinLitGroup_iff]
                    simp only [A_rest, List.mem_map] at hg'
                    rcases hg' with ⟨g₀, hg₀, rfl⟩
                    rcases (isMinLitGroup_iff A₁ g₀).mp
                        (hpart₁.1 g₀ (by simp [hA₁g, hg₀])) with
                        ⟨a, ha, rfl, hta⟩ | ⟨a, b, hab, ha, hb, rfl, hnla, hnega⟩
                    · have ha0 : a ≠ 0 := fun h ↦ hdisj {a} hg₀ (by simp [h])
                      left
                      exact ⟨a - 1, by simp [A_rest]; omega, by simp,
                        by rw [hget_rest a ha ha0, hta]⟩
                    · have ha0 : a ≠ 0 := fun h ↦ hdisj {a, b} hg₀ (by simp [h])
                      have hb0 : b ≠ 0 := fun h ↦ hdisj {a, b} hg₀ (by simp [h])
                      right
                      refine ⟨a - 1, b - 1, by omega, by simp [A_rest]; omega,
                        by simp [A_rest]; omega, by simp, ?_, ?_⟩
                      · rw [hget_rest a ha ha0]; exact hnla
                      · rw [hget_rest a ha ha0, hget_rest b hb hb0]; exact hnega
                  · intro k hk
                    rw [isHoused_iff]
                    simp only [A_rest, List.length_drop] at hk
                    rcases (isHoused_iff A₁ (k + 1)).mp (hpart₁.2.1 (k + 1) (by omega)) with
                      ⟨g₀, hg₀, hmem⟩
                    rw [hA₁g, List.mem_cons] at hg₀
                    rcases hg₀ with rfl | hg₀
                    · simp at hmem
                    · exact ⟨g₀.image (· - 1), List.mem_map_of_mem hg₀,
                        Finset.mem_image.mpr ⟨k + 1, hmem, by omega⟩⟩
                  · have hp := hpart₁.2.2
                    rw [hA₁g, List.pairwise_cons] at hp
                    simp only [A_rest, List.pairwise_map]
                    refine hp.2.imp_of_mem ?_
                    intro g₁ g₂ hg₁ hg₂ hdj
                    have h10 := hdisj g₁ hg₁
                    have h20 := hdisj g₂ hg₂
                    rw [Finset.disjoint_left] at hdj ⊢
                    intro x hx₁ hx₂
                    rw [Finset.mem_image] at hx₁ hx₂
                    rcases hx₁ with ⟨a, ha, rfl⟩
                    rcases hx₂ with ⟨b, hb, heq⟩
                    have : a ≠ 0 := fun h ↦ h10 (h ▸ ha)
                    have : b ≠ 0 := fun h ↦ h20 (h ▸ hb)
                    have hab : a = b := by omega
                    exact hdj ha (hab ▸ hb)
                rw [← hmix_eq]
                exact Provable.mix Provable.axiom_top
                  (ih A_rest (by simp [A_rest, hrest₁_len]) hpart_rest)
          · -- Move index `i` to `0`, move the new index of `j` to `1`, then split off `axiomNeg`.
            obtain ⟨A₁, hlen₁, hglen₁, hpart₁, _, hgrp₁, hpool0, _, hprov₁⟩ :=
              swapPool_move_left A hA 0 i (Nat.zero_le i) hi
            apply hprov₁
            let j' := if j < i then j + 1 else j
            have hj'_pos : 1 ≤ j' := by simp only [j']; split_ifs <;> omega
            have hj'_lt : j' < A₁.pool.length := by simp only [j']; split_ifs <;> omega
            obtain ⟨A₂, hlen₂, hglen₂, hpart₂, _, hgrp₂, hpool1, hpool_lt1, hprov₂⟩ :=
              swapPool_move_left A₁ hpart₁ 1 j' hj'_pos hj'_lt
            apply hprov₂
            cases hA₂g : A₂.groups with
            | nil => simp [hA₂g, hAg] at hglen₁ hglen₂; omega
            | cons g₂ rest₂ =>
                have hg₂ : g₂ = {0, 1} := by
                  have h0₁ := hgrp₁ 0 (by simp [hAg])
                  have h0₂ := hgrp₂ 0 (by rw [hglen₁]; simp [hAg])
                  simp only [hA₂g, List.getElem_cons_zero] at h0₂
                  rw [h0₁] at h0₂
                  simp only [hAg, List.getElem_cons_zero, Finset.image_insert,
                    Finset.image_singleton, Nat.not_lt_zero, ↓reduceIte, hne.symm] at h0₂
                  have hj'eq : (if j < i then j + 1 else j) = j' := rfl
                  rw [hj'eq] at h0₂
                  have hf2j : (if j' < 1 then j' else if j' = j' then 1
                      else if j' < j' then j' + 1 else j') = 1 := by split_ifs <;> omega
                  have hj'ne : j' ≠ 0 := by omega
                  simpa [hf2j, hj'ne] using h0₂
                subst hg₂
                have hrest₂_len : rest₂.length = m := by
                  have : A₂.groups.length = m + 1 := by omega
                  simpa [hA₂g] using this
                have hA₂p_gt1 : 1 < A₂.pool.length := by omega
                have hA₂p0 : A₂.pool[0]'(by omega) = A.pool[i]'hi := by
                  rw [hpool_lt1 0 Nat.zero_lt_one, hpool0]
                have hA₂p1 : A₂.pool[1]'hA₂p_gt1 = (A.pool[i]'hi).neg := by
                  rcases (isMinLitGroup_iff A₂ {0, 1}).mp
                      (hpart₂.1 {0, 1} (by simp [hA₂g])) with
                      ⟨a, _, hcard, _⟩ | ⟨a, b, hab, ha, hb, hpair, _, hnegab⟩
                  · have := congrArg Finset.card hcard; simp at this
                  · have h0in : 0 ∈ ({a, b} : Finset ℕ) := by rw [← hpair]; simp
                    have h1in : 1 ∈ ({a, b} : Finset ℕ) := by rw [← hpair]; simp
                    simp only [Finset.mem_insert, Finset.mem_singleton] at h0in h1in
                    rcases h0in with h0a | h0b <;> rcases h1in with h1a | h1b
                    · omega
                    · subst h0a h1b; simpa [hA₂p0] using hnegab
                    · subst h0b h1a
                      have := congrArg Formula.neg hnegab
                      simpa [Formula.neg_neg, hA₂p0] using this.symm
                    · omega
                have hdisj : ∀ g' ∈ rest₂, 0 ∉ g' ∧ 1 ∉ g' := by
                  have hp := hpart₂.2.2
                  rw [hA₂g, List.pairwise_cons] at hp
                  intro g' hg'
                  have hd := hp.1 g' hg'
                  exact ⟨Finset.disjoint_left.mp hd (by simp),
                    Finset.disjoint_left.mp hd (by simp)⟩
                let A_rest : Cirquent Gen Elem :=
                  ⟨A₂.pool.drop 2, rest₂.map (Finset.image (· - 2)), by
                    intro g' hg' k hk
                    rw [List.mem_map] at hg'; rcases hg' with ⟨g₀, hg₀, rfl⟩
                    rw [Finset.mem_image] at hk; rcases hk with ⟨x, hx, rfl⟩
                    have ⟨h0, h1⟩ := hdisj g₀ hg₀
                    have hx2 : 2 ≤ x := by
                      have : x ≠ 0 := fun h ↦ h0 (h ▸ hx)
                      have : x ≠ 1 := fun h ↦ h1 (h ▸ hx)
                      omega
                    have hxlt := A₂.groups_subset g₀ (by simp [hA₂g, hg₀]) x hx
                    simp only [List.length_drop]; omega⟩
                have hmix_eq : (Cirquent.axiomNeg (A.pool[i]'hi)).mix A_rest = A₂ := by
                  refine Cirquent.ext ?_ ?_
                  · simp only [Cirquent.mix_pool, Cirquent.axiomNeg_pool, A_rest]
                    cases hp0 : A₂.pool with
                    | nil => simp [hp0] at hA₂p_gt1
                    | cons x0 tl0 =>
                        cases hp1 : tl0 with
                        | nil => simp [hp0, hp1] at hA₂p_gt1
                        | cons x1 tl1 =>
                            have hx0 : x0 = A.pool[i]'hi := by simpa [hp0] using hA₂p0
                            have hx1 : x1 = (A.pool[i]'hi).neg := by
                              simpa [hp0, hp1] using hA₂p1
                            simp [hx0, hx1]
                  · simp only [Cirquent.mix_groups, Cirquent.axiomNeg_groups,
                      Cirquent.axiomNeg_pool, List.length_cons, List.length_nil, A_rest, hA₂g,
                      List.cons_append, List.nil_append, List.map_map, List.cons.injEq,
                      true_and]
                    conv_rhs => rw [← List.map_id rest₂]
                    apply List.map_congr_left
                    intro g₀ hg₀
                    ext x
                    simp only [Function.comp_apply, id_eq, Finset.mem_image]
                    constructor
                    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
                      have ⟨h0, h1⟩ := hdisj g₀ hg₀
                      have : y ≠ 0 := fun h ↦ h0 (h ▸ hy)
                      have : y ≠ 1 := fun h ↦ h1 (h ▸ hy)
                      have : y - 2 + 2 = y := by omega
                      rwa [this]
                    · intro hx
                      have ⟨h0, h1⟩ := hdisj g₀ hg₀
                      have : x ≠ 0 := fun h ↦ h0 (h ▸ hx)
                      have : x ≠ 1 := fun h ↦ h1 (h ▸ hx)
                      exact ⟨x - 2, ⟨x, hx, rfl⟩, by omega⟩
                have hpart_rest : IsLitPartition A_rest := by
                  have hget_rest : ∀ x (hx : x < A₂.pool.length) (hx2 : 2 ≤ x),
                      A_rest.pool[x - 2]'(by simp [A_rest]; omega) = A₂.pool[x]'hx := by
                    intro x hx hx2
                    simp only [A_rest, List.getElem_drop]
                    congr 1; omega
                  refine ⟨?_, ?_, ?_⟩
                  · intro g' hg'
                    rw [isMinLitGroup_iff]
                    simp only [A_rest, List.mem_map] at hg'
                    rcases hg' with ⟨g₀, hg₀, rfl⟩
                    have ⟨h0, h1⟩ := hdisj g₀ hg₀
                    rcases (isMinLitGroup_iff A₂ g₀).mp
                        (hpart₂.1 g₀ (by simp [hA₂g, hg₀])) with
                        ⟨a, ha, rfl, hta⟩ | ⟨a, b, hab, ha, hb, rfl, hnla, hnega⟩
                    · have ha2 : 2 ≤ a := by
                        have : a ≠ 0 := fun h ↦ h0 (by simp [h])
                        have : a ≠ 1 := fun h ↦ h1 (by simp [h]); omega
                      left
                      exact ⟨a - 2, by simp [A_rest]; omega, by simp,
                        by rw [hget_rest a ha ha2, hta]⟩
                    · have ha2 : 2 ≤ a := by
                        have : a ≠ 0 := fun h ↦ h0 (by simp [h])
                        have : a ≠ 1 := fun h ↦ h1 (by simp [h]); omega
                      have hb2 : 2 ≤ b := by
                        have : b ≠ 0 := fun h ↦ h0 (by simp [h])
                        have : b ≠ 1 := fun h ↦ h1 (by simp [h]); omega
                      right
                      refine ⟨a - 2, b - 2, by omega, by simp [A_rest]; omega,
                        by simp [A_rest]; omega, by simp, ?_, ?_⟩
                      · rw [hget_rest a ha ha2]; exact hnla
                      · rw [hget_rest a ha ha2, hget_rest b hb hb2]; exact hnega
                  · intro k hk
                    rw [isHoused_iff]
                    simp only [A_rest, List.length_drop] at hk
                    rcases (isHoused_iff A₂ (k + 2)).mp (hpart₂.2.1 (k + 2) (by omega)) with
                      ⟨g₀, hg₀, hmem⟩
                    rw [hA₂g, List.mem_cons] at hg₀
                    rcases hg₀ with rfl | hg₀
                    · simp at hmem
                    · exact ⟨g₀.image (· - 2), List.mem_map_of_mem hg₀,
                        Finset.mem_image.mpr ⟨k + 2, hmem, by omega⟩⟩
                  · have hp := hpart₂.2.2
                    rw [hA₂g, List.pairwise_cons] at hp
                    simp only [A_rest, List.pairwise_map]
                    refine hp.2.imp_of_mem ?_
                    intro g₁ g₂ hg₁ hg₂ hdj
                    have ⟨h10, h11⟩ := hdisj g₁ hg₁
                    have ⟨h20, h21⟩ := hdisj g₂ hg₂
                    rw [Finset.disjoint_left] at hdj ⊢
                    intro x hx₁ hx₂
                    rw [Finset.mem_image] at hx₁ hx₂
                    rcases hx₁ with ⟨a, ha, rfl⟩
                    rcases hx₂ with ⟨b, hb, heq⟩
                    have : a ≠ 0 := fun h ↦ h10 (h ▸ ha)
                    have : a ≠ 1 := fun h ↦ h11 (h ▸ ha)
                    have : b ≠ 0 := fun h ↦ h20 (h ▸ hb)
                    have : b ≠ 1 := fun h ↦ h21 (h ▸ hb)
                    have hab : a = b := by omega
                    exact hdj ha (hab ▸ hb)
                rw [← hmix_eq]
                exact Provable.mix (Provable.axiom_neg _)
                  (ih A_rest (by simp [A_rest, hrest₂_len]) hpart_rest)

/-- Helper: counting 3 distinct pool indices all carrying general atom `P` contradicts binarity. -/
private theorem genCount_ge_three_of_three_indices [DecidableEq Gen]
    {C : Cirquent Gen Elem} {i j₁ j₂ : ℕ} (hi : i < C.pool.length) (hj₁ : j₁ < C.pool.length)
    (hj₂ : j₂ < C.pool.length) (h1 : i ≠ j₁) (h2 : i ≠ j₂) (h3 : j₁ ≠ j₂) {P : Gen}
    (hPi : 1 ≤ (C.pool[i]'hi).genCount P)
    (hPj₁ : 1 ≤ (C.pool[j₁]'hj₁).genCount P)
    (hPj₂ : 1 ≤ (C.pool[j₂]'hj₂).genCount P) :
    3 ≤ C.genCount P := by
  have hsum : ∀ (l : List (Formula Gen Elem)) (a b c : ℕ)
      (ha : a < l.length) (hb : b < l.length) (hc : c < l.length),
      a ≠ b → a ≠ c → b ≠ c →
      (l[a]'ha).genCount P + (l[b]'hb).genCount P + (l[c]'hc).genCount P ≤
        Cirquent.poolSum (Formula.posCount P) l + Cirquent.poolSum (Formula.negCount P) l := by
    intro l
    induction l with
    | nil => intro a _ _ ha; simp at ha
    | cons F rest ih =>
        intro a b c ha hb hc hab hac hbc
        simp only [Cirquent.poolSum_cons]
        have hsing : ∀ (m : List (Formula Gen Elem)) (x : ℕ) (hx : x < m.length),
            (m[x]'hx).genCount P ≤
              Cirquent.poolSum (Formula.posCount P) m +
                Cirquent.poolSum (Formula.negCount P) m := by
          intro m
          induction m with
          | nil => intro x hx; simp at hx
          | cons G rs ihr =>
              intro x hx
              cases x with
              | zero => simp [Formula.genCount_eq_add]; omega
              | succ x' =>
                  have := ihr x' (by simpa using hx)
                  simp only [List.getElem_cons_succ, Cirquent.poolSum_cons] at this ⊢
                  omega
        have hpair : ∀ (m : List (Formula Gen Elem)) (x y : ℕ) (hx : x < m.length)
            (hy : y < m.length), x ≠ y →
            (m[x]'hx).genCount P + (m[y]'hy).genCount P ≤
              Cirquent.poolSum (Formula.posCount P) m +
                Cirquent.poolSum (Formula.negCount P) m := by
          intro m
          induction m with
          | nil => intro x _ hx; simp at hx
          | cons G rs ihr =>
              intro x y hx hy hxy
              cases x with
              | zero =>
                  cases y with
                  | zero => exact False.elim (hxy rfl)
                  | succ y' =>
                      have := hsing rs y' (by simpa using hy)
                      simp only [List.getElem_cons_zero, List.getElem_cons_succ,
                        Cirquent.poolSum_cons, Formula.genCount_eq_add] at this ⊢
                      omega
              | succ x' =>
                  cases y with
                  | zero =>
                      have := hsing rs x' (by simpa using hx)
                      simp only [List.getElem_cons_zero, List.getElem_cons_succ,
                        Cirquent.poolSum_cons, Formula.genCount_eq_add] at this ⊢
                      omega
                  | succ y' =>
                      have := ihr x' y' (by simpa using hx) (by simpa using hy) (by omega)
                      simp only [List.getElem_cons_succ, Cirquent.poolSum_cons] at this ⊢
                      omega
        cases a with
        | zero =>
            cases b with
            | zero => exact False.elim (hab rfl)
            | succ b' =>
                cases c with
                | zero => exact False.elim (hac rfl)
                | succ c' =>
                    have := hpair rest b' c' (by simpa using hb) (by simpa using hc) (by omega)
                    simp only [List.getElem_cons_zero, List.getElem_cons_succ,
                      Formula.genCount_eq_add] at this ⊢
                    omega
        | succ a' =>
            cases b with
            | zero =>
                cases c with
                | zero => exact False.elim (hbc rfl)
                | succ c' =>
                    have := hpair rest a' c' (by simpa using ha) (by simpa using hc) (by omega)
                    simp only [List.getElem_cons_zero, List.getElem_cons_succ,
                      Formula.genCount_eq_add] at this ⊢
                    omega
            | succ b' =>
                cases c with
                | zero =>
                    have := hpair rest a' b' (by simpa using ha) (by simpa using hb) (by omega)
                    simp only [List.getElem_cons_zero, List.getElem_cons_succ,
                      Formula.genCount_eq_add] at this ⊢
                    omega
                | succ c' =>
                    have := ih a' b' c' (by simpa using ha) (by simpa using hb) (by simpa using hc)
                      (by omega) (by omega) (by omega)
                    simp only [List.getElem_cons_succ] at this ⊢
                    omega
  have := hsum C.pool i j₁ j₂ hi hj₁ hj₂ h1 h2 h3
  rw [Cirquent.genCount_eq_add, Cirquent.posCount_eq_poolSum, Cirquent.negCount_eq_poolSum]
  omega

/-- Every binary tautology is provable in **CL6**. -/
theorem provable_of_binaryTautology [DecidableEq Gen] {C : Cirquent Gen Elem}
    (hbin : C.IsBinary) (htaut : C.IsTautology) : Provable C := by
  refine provable_of_nodup_unshared_binary (fun E hEbin hEmin hEhoused hEunsh hEnd ↦ ?_) hbin htaut
  apply provable_of_isLitPartition
  refine ⟨hEmin, hEhoused, ?_⟩
  refine hEnd.imp_of_mem ?_
  intro g₁ g₂ hg₁ hg₂ hne
  rw [Finset.disjoint_left]
  intro i hi₁ hi₂
  have hi_lt : i < E.pool.length := E.groups_subset g₁ hg₁ i hi₁
  have hgc2 : 2 ≤ groupCount E i := by
    have hsplit : ∃ l₁ l₂ l₃, E.groups = l₁ ++ [g₁] ++ l₂ ++ [g₂] ++ l₃ ∨
        E.groups = l₁ ++ [g₂] ++ l₂ ++ [g₁] ++ l₃ := by
      obtain ⟨a, b, hab⟩ := List.append_of_mem hg₁
      have hg₂' : g₂ ∈ a ++ g₁ :: b := hab ▸ hg₂
      simp only [List.mem_append, List.mem_cons] at hg₂'
      rcases hg₂' with ha | rfl | hb
      · obtain ⟨c, d, rfl⟩ := List.append_of_mem ha
        exact ⟨c, d, b, Or.inr (by simpa [List.append_assoc] using hab)⟩
      · exact False.elim (hne rfl)
      · obtain ⟨c, d, rfl⟩ := List.append_of_mem hb
        exact ⟨a, c, d, Or.inl (by simpa [List.append_assoc] using hab)⟩
    rcases hsplit with ⟨l₁, l₂, l₃, h | h⟩ <;>
      simp [groupCount_eq, h, List.countP_append, hi₁, hi₂] <;> omega
  have hnotElem : ¬ (E.pool[i]'hi_lt).IsElementary := fun hElem ↦ by
    have := hEunsh i hi_lt hElem
    omega
  have hextract : ∀ g ∈ E.groups, i ∈ g →
      ∃ j, j ≠ i ∧ ∃ hj : j < E.pool.length, g = {i, j} ∧
        E.pool[j]'hj = (E.pool[i]'hi_lt).neg := by
    intro g hg hig
    rcases (isMinLitGroup_iff E g).mp (hEmin g hg) with
        ⟨a, ha, rfl, htop⟩ | ⟨a, b, hab, ha, hb, rfl, _, hneg⟩
    · simp only [Finset.mem_singleton] at hig
      subst hig
      exact False.elim (hnotElem (by rw [htop]; exact Formula.isElementary_top))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hig
      rcases hig with rfl | rfl
      · exact ⟨b, hab.symm, hb, rfl, hneg⟩
      · exact ⟨a, hab, ha, by ext x; simp [or_comm], by rw [hneg, Formula.neg_neg]⟩
  obtain ⟨j₁, hj₁_ne, hj₁_lt, hg₁_eq, hFj₁⟩ := hextract g₁ hg₁ hi₁
  obtain ⟨j₂, hj₂_ne, hj₂_lt, hg₂_eq, hFj₂⟩ := hextract g₂ hg₂ hi₂
  have hj12 : j₁ ≠ j₂ := fun heq ↦ hne (by rw [hg₁_eq, hg₂_eq, heq])
  have hnl : (E.pool[i]'hi_lt).IsNonLogicalLiteral := by
    rcases (isMinLitGroup_iff E g₁).mp (hEmin g₁ hg₁) with
        ⟨a, ha, rfl, htop⟩ | ⟨a, b, _, ha, hb, heq, hnla, hnega⟩
    · simp only [Finset.mem_singleton] at hi₁; subst hi₁
      exact False.elim (hnotElem (by rw [htop]; exact Formula.isElementary_top))
    · rw [heq] at hi₁; simp only [Finset.mem_insert, Finset.mem_singleton] at hi₁
      rcases hi₁ with rfl | rfl
      · exact hnla
      · rw [hnega]
        cases hFa : E.pool[a]'ha with
        | elemLit _ _ => simp [Formula.isNonLogicalLiteral_elemLit]
        | genLit _ _ => simp [Formula.isNonLogicalLiteral_genLit]
        | top => rw [hFa] at hnla; exact (Formula.not_isNonLogicalLiteral_top hnla).elim
        | bot => rw [hFa] at hnla; exact (Formula.not_isNonLogicalLiteral_bot hnla).elim
        | and _ _ => rw [hFa] at hnla; exact (Formula.not_isNonLogicalLiteral_and _ _ hnla).elim
        | or _ _ => rw [hFa] at hnla; exact (Formula.not_isNonLogicalLiteral_or _ _ hnla).elim
  cases hFi : E.pool[i]'hi_lt with
  | top => rw [hFi] at hnl; exact (Formula.not_isNonLogicalLiteral_top hnl).elim
  | bot => rw [hFi] at hnl; exact (Formula.not_isNonLogicalLiteral_bot hnl).elim
  | and _ _ => rw [hFi] at hnl; exact (Formula.not_isNonLogicalLiteral_and _ _ hnl).elim
  | or _ _ => rw [hFi] at hnl; exact (Formula.not_isNonLogicalLiteral_or _ _ hnl).elim
  | elemLit _ _ => exact hnotElem (by rw [hFi]; exact Formula.isElementary_elemLit _ _)
  | genLit b P =>
      have h3 : 3 ≤ E.genCount P := by
        refine genCount_ge_three_of_three_indices hi_lt hj₁_lt hj₂_lt
          hj₁_ne.symm hj₂_ne.symm hj12 ?_ ?_ ?_
        · rw [hFi, Formula.genCount_eq_add]; cases b <;> simp
        · rw [hFj₁, hFi, Formula.neg_genLit, Formula.genCount_eq_add]; cases b <;> simp
        · rw [hFj₂, hFi, Formula.neg_genLit, Formula.genCount_eq_add]; cases b <;> simp
      have hle2 := (Cirquent.isBinary_iff E).mp hEbin P
      omega

/-- **Lemma 7** (`main.tex:401-662`): A cirquent is provable in **CL6** if and only if it is an
instance of a binary tautology. -/
theorem lemma_7 [DecidableEq Gen] [Infinite Gen] (C : Cirquent Gen Elem) :
    Provable C ↔ C.IsInstanceOfBinaryTautology := by
  constructor
  · exact isInstanceOfBinaryTautology_of_provable
  · intro h
    rw [Cirquent.isInstanceOfBinaryTautology_iff] at h
    rcases h with ⟨T, hbin, htaut, hinst⟩
    exact provable_of_isInstance (provable_of_binaryTautology hbin htaut) hinst

/-- Warm-up exercise (`main.tex:330-332`, negative part): **CL6** does not prove `P → P ∧ P`
for any general atom `P`. -/
theorem cl6_not_provable_gen_contraction [Infinite Gen] (P : Gen) :
    ¬ Provable (Cirquent.ofFormula
      (Formula.imp (.genLit true P) (.and (.genLit true P) (.genLit true P))) :
      Cirquent Gen Elem) := by
  classical
  intro hprov
  have hinst := (lemma_7 _).mp hprov
  rw [Cirquent.isInstanceOfBinaryTautology_iff] at hinst
  rcases hinst with ⟨T, hbin, htaut, hI⟩
  rw [Cirquent.isInstance_ofFormula_iff] at hI
  rcases hI with ⟨T₀, rfl, σ, hσ⟩
  rw [Cirquent.isTautology_ofFormula_iff] at htaut
  rw [Cirquent.isBinary_iff] at hbin
  simp only [Formula.imp_eq, Formula.neg_genLit, Bool.not_true] at hσ
  cases T₀ with
  | top | bot | elemLit _ _ | and _ _ => simp at hσ
  | genLit b Q =>
      have hM : (Formula.genLit b Q : Formula Gen Elem).eval
          ⟨fun _ ↦ !b, fun _ ↦ false⟩ = true := htaut _
      cases b <;> simp at hM
  | or A B =>
      simp only [Formula.subst_or, Formula.or.injEq] at hσ
      rcases hσ with ⟨hA, hB⟩
      cases A with
      | top | bot | elemLit _ _ | and _ _ | or _ _ => simp at hA
      | genLit b₁ Q₁ =>
          cases B with
          | top | bot | elemLit _ _ | or _ _ => simp at hB
          | genLit b₂ Q₂ =>
              have hne : Q₁ ≠ Q₂ := by
                intro heq; subst heq
                cases b₁ <;> cases b₂
                · simp only [Formula.subst_genLit_false] at hA hB
                  rw [hA] at hB; cases hB
                · simp only [Formula.subst_genLit_false, Formula.subst_genLit_true] at hA hB
                  have hneg := congrArg Formula.neg hA
                  simp only [Formula.neg_neg, Formula.neg_genLit, Bool.not_false] at hneg
                  rw [hneg] at hB; cases hB
                · simp only [Formula.subst_genLit_true, Formula.subst_genLit_false] at hA hB
                  have hneg := congrArg Formula.neg hB
                  simp only [Formula.neg_neg, Formula.neg_and] at hneg
                  rw [hA] at hneg; cases hneg
                · simp only [Formula.subst_genLit_true] at hA hB
                  rw [hA] at hB; cases hB
              let M : Model Gen Elem :=
                ⟨fun X ↦ if X = Q₁ then !b₁ else !b₂, fun _ ↦ false⟩
              have hM := htaut M
              cases b₁ <;> cases b₂ <;> simp [M, Ne.symm hne] at hM
          | and B₁ B₂ =>
              simp only [Formula.subst_and, Formula.and.injEq] at hB
              rcases hB with ⟨hB₁, hB₂⟩
              cases B₁ with
              | top | bot | elemLit _ _ | and _ _ | or _ _ => simp at hB₁
              | genLit b₂ Q₂ =>
                  cases B₂ with
                  | top | bot | elemLit _ _ | and _ _ | or _ _ => simp at hB₂
                  | genLit b₃ Q₃ =>
                      have hnotall : ¬ (Q₁ = Q₂ ∧ Q₁ = Q₃) := by
                        rintro ⟨rfl, rfl⟩
                        have hle := hbin Q₁
                        simp only [Cirquent.genCount_ofFormula, Formula.genCount_eq_add,
                          Formula.posCount_or, Formula.posCount_and, Formula.negCount_or,
                          Formula.negCount_and] at hle
                        cases b₁ <;> cases b₂ <;> cases b₃ <;> simp at hle
                      by_cases h12 : Q₁ = Q₂
                      · have h13 : Q₁ ≠ Q₃ := fun h ↦ hnotall ⟨h12, h⟩
                        let M : Model Gen Elem :=
                          ⟨fun X ↦ if X = Q₁ then !b₁ else !b₃, fun _ ↦ false⟩
                        have hM := htaut M
                        cases b₁ <;> cases b₃ <;> simp [M, Ne.symm h13] at hM
                      · let M : Model Gen Elem :=
                          ⟨fun X ↦ if X = Q₁ then !b₁ else !b₂, fun _ ↦ false⟩
                        have hM := htaut M
                        cases b₁ <;> cases b₂ <;> simp [M, Ne.symm h12] at hM

end CL6

end Papers.arxiv_1106_2272

end
