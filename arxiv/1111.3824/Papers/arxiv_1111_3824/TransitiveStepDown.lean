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

public import PaperLib.Combinatorics.Ramsey.TransitiveBounds

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Ring

/-!
# Transitive Erdős–Rado Step-Down and Tower Upper Bounds

This module formalizes Section 3 of Marek Eliáš and Jiří Matoušek,
*Higher-order Erdős–Szekeres theorems* (`arXiv:1111.3824v2`): the inductive Erdős–Rado step-down
construction for two-color transitive hypergraph Ramsey numbers and the resulting iterated
exponential tower upper bound $\mathrm{R}^{\mathrm{trans}}_{k+1}(n) \le \mathrm{twr}_k(O(n))$.

## Main declarations

- `Papers.arxiv_1111_3824.transitiveRamsey₂_succ_le_two_pow`: the step-down recurrence
  `transitiveRamsey₂ (k + 1) n n ≤ 2 ^ (transitiveRamsey₂ k n n ^ k)` for all `1 ≤ k`
  (Eq. (1)).
- `Papers.arxiv_1111_3824.transitiveRamsey₂_succ_le_tower`: the tower upper bound
  `∃ C ≥ 1, ∀ n, transitiveRamsey₂ (k + 1) n n ≤ tower k (C * n)` for all `2 ≤ k`
  (combinatorial core of Theorem 1.4).

## Source correspondence

Corresponds to `arxiv.tex` (`arXiv:1111.3824v2`), Section 3 (lines 912–1008):
- Eq. (1): `transitiveRamsey₂_succ_le_two_pow`.
- Section 3 proof of Theorem 1.4: `transitiveRamsey₂_succ_le_tower`.
-/

public section

namespace Papers.arxiv_1111_3824

open Finset

private lemma preimage_map_eq_self {M N : ℕ} (ι : Fin M ↪o Fin N) {s : Finset (Fin N)}
    (hs : ∀ x ∈ s, x ∈ Set.range ι) :
    (s.preimage ι ι.injective.injOn).map ι.toEmbedding = s := by
  ext x
  simp only [mem_map, mem_preimage, RelEmbedding.coe_toEmbedding]
  exact ⟨fun ⟨u, hu, hux⟩ ↦ hux ▸ hu, fun hx ↦ let ⟨u, hu⟩ := hs x hx; ⟨u, hu ▸ hx, hu⟩⟩

private lemma pow_add_one_sub_le_two_pow {M k : ℕ} (hk : 1 ≤ k) (hM : k ≤ M) :
    (2 ^ (M ^ (k - 1))) ^ (M - (k - 1)) + (k - 1) ≤ 2 ^ (M ^ k) := by
  rw [← pow_mul]
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp
  · have hM2 : 2 ≤ M := by omega
    have hpow_ge : k ≤ M ^ (k - 1) := by
      have h2 : k ≤ 2 ^ (k - 1) := by
        obtain ⟨m, hk_eq⟩ := Nat.exists_eq_add_of_le' hk2
        have hk1 : k - 1 = m + 1 := by omega
        rw [hk1]
        clear hk hk2 hM hM2 hk1
        subst hk_eq
        induction m with
        | zero => simp
        | succ m ih =>
          calc m + 1 + 2 ≤ 2 ^ (m + 1) + 2 ^ (m + 1) := by
                have := Nat.one_le_pow (m + 1) 2 (by norm_num); omega
            _ = 2 ^ (m + 1 + 1) := by rw [pow_succ]; ring
      exact h2.trans (Nat.pow_le_pow_left hM2 (k - 1))
    have h1 : M ^ (k - 1) * (M - (k - 1)) + 1 ≤ M ^ k := by
      rw [Nat.mul_sub, ← pow_succ, Nat.sub_add_cancel hk, mul_comm (M ^ (k - 1)) (k - 1)]
      have hge : 1 ≤ (k - 1) * M ^ (k - 1) :=
        Nat.mul_pos (by omega) (Nat.one_le_pow _ _ (by omega))
      have hle : (k - 1) * M ^ (k - 1) ≤ M ^ k := by
        rw [show M ^ k = M ^ (k - 1) * M by rw [← pow_succ, Nat.sub_add_cancel hk], mul_comm]
        exact Nat.mul_le_mul_left _ (by omega)
      omega
    have hk_le_pow : k - 1 ≤ 2 ^ (M ^ k - 1) := by
      have hk1_le : k - 1 ≤ M ^ k - 1 := by
        have hlt : k ≤ M ^ k := hpow_ge.trans (Nat.pow_le_pow_right (by omega) (by omega))
        omega
      exact hk1_le.trans (Nat.lt_two_pow_self.le)
    have hpow_le : 2 ^ (M ^ (k - 1) * (M - (k - 1))) ≤ 2 ^ (M ^ k - 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 2 ^ (M ^ (k - 1) * (M - (k - 1))) + (k - 1)
        ≤ 2 ^ (M ^ k - 1) + 2 ^ (M ^ k - 1) := Nat.add_le_add hpow_le hk_le_pow
      _ = 2 ^ ((M ^ k - 1) + 1) := by rw [pow_succ]; ring
      _ = 2 ^ (M ^ k) := by rw [Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))]

private lemma choose_le_pow_pred {m k M : ℕ} (hk : 1 ≤ k) (hm : m < M) :
    Nat.choose m (k - 1) ≤ M ^ (k - 1) := by
  rcases eq_or_lt_of_le hk with rfl | _
  · simp
  · exact (Nat.choose_le_pow m (k - 1)).trans (Nat.pow_le_pow_left hm.le (k - 1))

private lemma exists_fiber_ge_of_card_ge {α β : Type*} [Fintype β] [DecidableEq β]
    {X : Finset α} {f : α → β} {Q r : ℕ} (hr : 1 ≤ r) (hQ : 2 ≤ Q)
    (hbQ : Fintype.card β ≤ Q) (hX : Q ^ r ≤ X.card + 1) :
    ∃ y : β, Q ^ (r - 1) ≤ (X.filter fun x ↦ f x = y).card := by
  classical
  by_contra! hlt
  have hsum : (∑ y : β, (X.filter fun x ↦ f x = y).card) = X.card := by
    rw [← card_biUnion]
    · congr 1; ext x; simp
    · intro y _ z _ hyz
      exact disjoint_filter.mpr fun x _ h1 h2 ↦ hyz (h1.symm.trans h2)
  have hle_each : ∀ y : β, (X.filter fun x ↦ f x = y).card ≤ Q ^ (r - 1) - 1 := fun y ↦ by
    have := hlt y; omega
  have hsum_le : X.card ≤ Fintype.card β * (Q ^ (r - 1) - 1) := by
    rw [← hsum]
    calc (∑ y : β, (X.filter fun x ↦ f x = y).card)
        ≤ ∑ _ : β, (Q ^ (r - 1) - 1) := sum_le_sum fun y _ ↦ hle_each y
      _ = Fintype.card β * (Q ^ (r - 1) - 1) := by simp
  have hlt2 : Fintype.card β * (Q ^ (r - 1) - 1) + 1 < Q ^ r := by
    have hQr_eq : Q * Q ^ (r - 1) = Q ^ r := by rw [← pow_succ', Nat.sub_add_cancel hr]
    have hmul : Fintype.card β * (Q ^ (r - 1) - 1) ≤ Q * (Q ^ (r - 1) - 1) :=
      Nat.mul_le_mul_right _ hbQ
    have hsub : Q * (Q ^ (r - 1) - 1) = Q ^ r - Q := by rw [Nat.mul_sub, mul_one, hQr_eq]
    have hQle : Q ≤ Q ^ r := by simpa using (Nat.pow_le_pow_right (by omega : 1 ≤ Q) hr)
    omega
  omega

private lemma uniformMono_lift_succ {M N k n : ℕ} {A : Finset (Fin N)}
    {c : {e : Finset (Fin N) // e.card = k + 1} → Fin 2}
    {xinf : Fin N} (hxinf : ∀ a ∈ A, a < xinf)
    (hcompat : ∀ (K : Finset (Fin N)), K ⊆ A → ∀ (hKcard : K.card = k)
      (x y : Fin N), x ∈ A → y = xinf →
      ∀ (hKx : ∀ a ∈ K, a < x) (hKy : ∀ a ∈ K, a < y),
      c ⟨insert x K, by rw [card_insert_of_notMem (fun hxK ↦ (hKx x hxK).false), hKcard]⟩ =
        c ⟨insert y K, by rw [card_insert_of_notMem (fun hyK ↦ (hKy y hyK).false), hKcard]⟩)
    {φ : Fin M ↪o Fin N} (hφ : ∀ u : Fin M, φ u ∈ A)
    {χstar : {e : Finset (Fin M) // e.card = k} → Fin 2}
    (hχstar : ∀ (e : Finset (Fin M)) (he : e.card = k),
      χstar ⟨e, he⟩ = c ⟨insert xinf (e.map φ.toEmbedding), by
        rw [card_insert_of_notMem (fun hx ↦ by
          rcases mem_map.mp hx with ⟨u, -, hu⟩; exact (hxinf _ (hu ▸ hφ u)).ne hu),
          card_map, he]⟩)
    {b : Fin 2} {S0 : Finset (Fin M)} (hS0card : S0.card = n)
    (hS0mono : IsUniformMono k χstar b S0) :
    (S0.map φ.toEmbedding).card = n ∧ IsUniformMono (k + 1) c b (S0.map φ.toEmbedding) := by
  classical
  refine ⟨(card_map _).trans hS0card, isUniformMono_iff.mpr fun e he heS ↦ ?_⟩
  let eM : Finset (Fin M) := e.preimage φ φ.injective.injOn
  have heM_sub : eM ⊆ S0 := preimage_subset heS
  have heM_map : eM.map φ.toEmbedding = e := preimage_map_eq_self φ (fun x hx ↦ by
    obtain ⟨u, _, rfl⟩ := mem_map.mp (heS hx); exact ⟨u, rfl⟩)
  have heM_card : eM.card = k + 1 := by rw [← card_map φ.toEmbedding, heM_map, he]
  have heM_ne : eM.Nonempty := card_pos.mp (by omega)
  let mMax := eM.max' heM_ne
  let K : Finset (Fin N) := (eM.erase mMax).map φ.toEmbedding
  have hKsub : K ⊆ A := fun x hx ↦ by rcases mem_map.mp hx with ⟨u, -, rfl⟩; exact hφ u
  have hKcard : K.card = k := by
    rw [card_map, card_erase_of_mem (max'_mem eM heM_ne), heM_card]; omega
  have hKmax : ∀ a ∈ K, a < φ mMax := fun a ha ↦ by
    rcases mem_map.mp ha with ⟨u, hu, rfl⟩
    exact φ.strictMono (lt_of_le_of_ne (le_max' eM u (erase_subset _ _ hu)) (mem_erase.mp hu).1)
  have hKxinf : ∀ a ∈ K, a < xinf := fun a ha ↦ hxinf a (hKsub ha)
  have he_eq : e = insert (φ mMax) K := by
    have hins : (insert mMax (eM.erase mMax)).map φ.toEmbedding =
        insert (φ mMax) ((eM.erase mMax).map φ.toEmbedding) := by
      rw [map_insert]; rfl
    rw [← heM_map, ← insert_erase (max'_mem eM heM_ne), hins]
  have h1 := hcompat K hKsub hKcard (φ mMax) xinf (hφ mMax) rfl hKmax hKxinf
  have her_card : (eM.erase mMax).card = k := by
    rw [card_erase_of_mem (max'_mem eM heM_ne), heM_card]; omega
  have h2 := hχstar (eM.erase mMax) her_card
  have h3 := isUniformMono_iff.mp hS0mono (eM.erase mMax) her_card
    ((erase_subset _ _).trans heM_sub)
  exact (congrArg c (Subtype.ext he_eq)).trans (h1.trans (h2.symm.trans h3))

private lemma transitiveRamsey₂_succ_le_two_pow_of_le {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    transitiveRamsey₂ (k + 1) n n ≤ 2 ^ (transitiveRamsey₂ k n n ^ k) := by
  classical
  set M := transitiveRamsey₂ k n n
  set Q := 2 ^ (M ^ (k - 1))
  set N := 2 ^ (M ^ k)
  have hM : k ≤ M := hkn.trans (le_transitiveRamsey₂_self k n)
  have hQ2 : 2 ≤ Q := by
    have h1 : 1 ≤ M ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
    calc 2 = 2 ^ 1 := by ring
      _ ≤ Q := Nat.pow_le_pow_right (by norm_num) h1
  rw [transitiveRamsey₂_le_iff, isTransitiveRamsey₂_iff]
  intro c hc
  have hinv : ∀ t ≤ M - (k - 1),
      ∃ A X : Finset (Fin N),
        A.card = (k - 1) + t ∧
        (∀ a ∈ A, ∀ x ∈ X, a < x) ∧
        Q ^ (M - ((k - 1) + t)) ≤ X.card ∧
        ∀ (K : Finset (Fin N)), K ⊆ A → ∀ (hKcard : K.card = k)
          (x y : Fin N), x ∈ A ∪ X → y ∈ A ∪ X →
          ∀ (hKx : ∀ a ∈ K, a < x) (hKy : ∀ a ∈ K, a < y),
          c ⟨insert x K, by rw [card_insert_of_notMem (fun hxK ↦ (hKx x hxK).false), hKcard]⟩ =
            c ⟨insert y K,
              by rw [card_insert_of_notMem (fun hyK ↦ (hKy y hyK).false), hKcard]⟩ := by
    intro t
    induction t with
    | zero =>
      intro _
      let A0 : Finset (Fin N) := Finset.univ.filter fun x ↦ x.val < k - 1
      let X0 : Finset (Fin N) := Finset.univ.filter fun x ↦ k - 1 ≤ x.val
      have hk_N : k - 1 + Q ^ (M - (k - 1)) ≤ N := by
        simpa [Q, N, add_comm] using pow_add_one_sub_le_two_pow hk hM
      have hA0card : A0.card = k - 1 := by
        let φ : A0 → Fin (k - 1) := fun x ↦ ⟨x.1.val, (mem_filter.mp x.2).2⟩
        let ψ : Fin (k - 1) → A0 := fun i ↦
          ⟨⟨i.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, i.isLt⟩⟩
        have hbij : Function.Bijective φ :=
          ⟨fun a b hab ↦ Subtype.ext (Fin.ext (Fin.mk.inj hab)), fun i ↦ ⟨ψ i, rfl⟩⟩
        rw [← Fintype.card_coe, Fintype.card_of_bijective hbij, Fintype.card_fin]
      have hX0card : X0.card = N - (k - 1) := by
        have hdisj : Disjoint A0 X0 :=
          disjoint_filter.mpr fun x _ h1 h2 ↦ (not_le_of_gt h1) h2
        have hunion : A0 ∪ X0 = Finset.univ := by
          ext x; simp only [A0, X0, mem_union, mem_filter, mem_univ, true_and]
          exact ⟨fun _ ↦ trivial, fun _ ↦ lt_or_ge x.val (k - 1)⟩
        have hsum := card_union_of_disjoint hdisj
        rw [hunion, card_univ, Fintype.card_fin, hA0card] at hsum; omega
      refine ⟨A0, X0, by simpa using hA0card, fun a ha x hx ↦
        Fin.lt_def.mpr ((mem_filter.mp ha).2.trans_le (mem_filter.mp hx).2),
        by rw [add_zero, hX0card]; omega, fun K hKsub hKcard ↦ ?_⟩
      exfalso; have hle := (card_le_card hKsub).trans_eq hA0card; omega
    | succ t ih =>
      intro ht
      obtain ⟨A, X, hAcard, hAX, hXcard, hcompat⟩ := ih (Nat.le_of_succ_le ht)
      set m := (k - 1) + t
      set r := M - m
      have hm_lt : m < M := by
        have h1 : k - 1 ≤ M := (Nat.sub_le k 1).trans hM
        have h2 : t + 1 ≤ M - (k - 1) := ht
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_succ_self t) (k - 1))
          ((Nat.add_le_add_left h2 (k - 1)).trans_eq (Nat.add_sub_of_le h1))
      have hr : 1 ≤ r := Nat.sub_pos_of_lt hm_lt
      have hXne : X.Nonempty := card_pos.mp ((Nat.one_le_pow r Q (by omega)).trans hXcard)
      let x₀ := X.min' hXne
      let A' := insert x₀ A
      let X' := X.erase x₀
      have hx₀_notA : x₀ ∉ A := fun hxA ↦ (hAX x₀ hxA x₀ (min'_mem X hXne)).false
      have hA'card : A'.card = (k - 1) + (t + 1) := by
        rw [card_insert_of_notMem hx₀_notA, hAcard, Nat.add_assoc]
      let fam := A.powersetCard (k - 1)
      let sig : X' → (fam → Fin 2) := fun x K ↦
        have hxA : ∀ a ∈ K.1, a < x₀ := fun a ha ↦
          hAX a ((mem_powersetCard.mp K.2).1 ha) x₀ (min'_mem X hXne)
        have hxx : ∀ a ∈ K.1, a < x.1 := fun a ha ↦
          hAX a ((mem_powersetCard.mp K.2).1 ha) x.1 (erase_subset _ _ x.2)
        have hx₀x : x₀ < x.1 :=
          lt_of_le_of_ne (min'_le X x.1 (erase_subset _ _ x.2)) (mem_erase.mp x.2).1.symm
        have hnot1 : x₀ ∉ K.1 := fun h ↦ (hxA x₀ h).false
        have hnot2 : x.1 ∉ insert x₀ K.1 := fun h ↦ by
          rcases mem_insert.mp h with hxeq | hmem
          · exact hx₀x.ne hxeq.symm
          · exact (hxx x.1 hmem).false
        c ⟨insert x.1 (insert x₀ K.1), by
          rw [card_insert_of_notMem hnot2, card_insert_of_notMem hnot1,
            (mem_powersetCard.mp K.2).2, Nat.sub_add_cancel hk]⟩
      have hcard_fn_le : Fintype.card (fam → Fin 2) ≤ Q := by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, card_powersetCard, hAcard]
        exact Nat.pow_le_pow_right (by norm_num) (choose_le_pow_pred hk hm_lt)
      have hX'card : Q ^ r ≤ X'.card + 1 := by
        rw [card_erase_add_one (min'_mem X hXne)]; exact hXcard
      let sigFin : Fin N → (fam → Fin 2) := fun x ↦
        if hx : x ∈ X' then sig ⟨x, hx⟩ else fun _ ↦ 0
      obtain ⟨y₀, hy₀⟩ := exists_fiber_ge_of_card_ge hr hQ2 hcard_fn_le hX'card (f := sigFin)
      let X'' := X'.filter fun x ↦ sigFin x = y₀
      have hX''sub : X'' ⊆ X' := filter_subset _ X'
      have hAX'' : ∀ a ∈ A', ∀ x ∈ X'', a < x := fun a ha x hx ↦ by
        have hxX' : x ∈ X' := hX''sub hx
        rcases mem_insert.mp ha with rfl | haA
        · exact lt_of_le_of_ne (min'_le X x (erase_subset _ _ hxX')) (mem_erase.mp hxX').1.symm
        · exact hAX a haA x (erase_subset _ _ hxX')
      have hcompat'' : ∀ (K : Finset (Fin N)), K ⊆ A' → ∀ (hKcard : K.card = k)
          (x y : Fin N), x ∈ A' ∪ X'' → y ∈ A' ∪ X'' →
          ∀ (hKx : ∀ a ∈ K, a < x) (hKy : ∀ a ∈ K, a < y),
          c ⟨insert x K, by rw [card_insert_of_notMem (fun hxK ↦ (hKx x hxK).false), hKcard]⟩ =
            c ⟨insert y K,
              by rw [card_insert_of_notMem (fun hyK ↦ (hKy y hyK).false), hKcard]⟩ := by
        intro K hKsub hKcard x y hx hy hKx hKy
        have hsubAX : A' ∪ X'' ⊆ A ∪ X := by
          intro z hz
          rcases mem_union.mp hz with hzA' | hzX''
          · rcases mem_insert.mp hzA' with rfl | hzA
            · exact mem_union_right A (min'_mem X hXne)
            · exact mem_union_left X hzA
          · exact mem_union_right A (erase_subset _ _ (hX''sub hzX''))
        by_cases hx₀K : x₀ ∈ K
        · let K₀ := K.erase x₀
          have hK₀sub : K₀ ⊆ A := fun a ha ↦ by
            rcases mem_insert.mp (hKsub (erase_subset _ _ ha)) with rfl | haA
            · exact absurd rfl (mem_erase.mp ha).1
            · exact haA
          have hK₀mem : K₀ ∈ fam :=
            mem_powersetCard.mpr ⟨hK₀sub, by rw [card_erase_of_mem hx₀K, hKcard]⟩
          have hxX'' : x ∈ X'' := by
            rcases mem_union.mp hx with hxA' | hxX''
            · exfalso; have hlt : x₀ < x := hKx x₀ hx₀K
              rcases mem_insert.mp hxA' with rfl | hxA
              · exact hlt.false
              · exact (hAX x hxA x₀ (min'_mem X hXne)).not_gt hlt
            · exact hxX''
          have hyX'' : y ∈ X'' := by
            rcases mem_union.mp hy with hyA' | hyX''
            · exfalso; have hlt : x₀ < y := hKy x₀ hx₀K
              rcases mem_insert.mp hyA' with rfl | hyA
              · exact hlt.false
              · exact (hAX y hyA x₀ (min'_mem X hXne)).not_gt hlt
            · exact hyX''
          have hxX' := hX''sub hxX''
          have hyX' := hX''sub hyX''
          have hsigx : sig ⟨x, hxX'⟩ ⟨K₀, hK₀mem⟩ = y₀ ⟨K₀, hK₀mem⟩ := by
            simpa [sigFin, hxX'] using congrFun (mem_filter.mp hxX'').2 ⟨K₀, hK₀mem⟩
          have hsigy : sig ⟨y, hyX'⟩ ⟨K₀, hK₀mem⟩ = y₀ ⟨K₀, hK₀mem⟩ := by
            simpa [sigFin, hyX'] using congrFun (mem_filter.mp hyX'').2 ⟨K₀, hK₀mem⟩
          have hKeq : insert x₀ K₀ = K := insert_erase hx₀K
          exact (congrArg c (Subtype.ext (by dsimp only; rw [hKeq]))).trans
            (hsigx.trans (hsigy.symm.trans
              (congrArg c (Subtype.ext (by dsimp only; rw [hKeq]))).symm))
        · have hKsubA : K ⊆ A := fun a ha ↦ by
            rcases mem_insert.mp (hKsub ha) with rfl | haA
            · exact absurd ha hx₀K
            · exact haA
          exact hcompat K hKsubA hKcard x y (hsubAX hx) (hsubAX hy) hKx hKy
      refine ⟨A', X'', hA'card, hAX'', ?_, hcompat''⟩
      have hsub_eq : M - ((k - 1) + (t + 1)) = r - 1 := by
        rw [← Nat.add_assoc, Nat.sub_add_eq]
      rw [hsub_eq]
      exact hy₀
  obtain ⟨A, X, hAcard, hAX, hXcard, hcompat⟩ := hinv (M - (k - 1)) le_rfl
  have hAM : A.card = M := hAcard.trans (Nat.add_sub_of_le ((Nat.sub_le k 1).trans hM))
  have hXne : X.Nonempty := by
    have h0 : M - (k - 1 + (M - (k - 1))) = 0 := by
      rw [Nat.add_sub_of_le ((Nat.sub_le k 1).trans hM), Nat.sub_self]
    rw [h0, pow_zero] at hXcard
    exact card_pos.mp hXcard
  let xinf := X.min' hXne
  have hxinf_X : xinf ∈ X := min'_mem X hXne
  have hxinf_gt : ∀ a ∈ A, a < xinf := fun a ha ↦ hAX a ha xinf hxinf_X
  let φ : Fin M ↪o Fin N := A.orderEmbOfFin hAM
  have hφ_mem : ∀ u : Fin M, φ u ∈ A := fun u ↦ orderEmbOfFin_mem A hAM u
  let χstar : {e : Finset (Fin M) // e.card = k} → Fin 2 := fun e ↦
    c ⟨insert xinf (e.1.map φ.toEmbedding), by
      rw [card_insert_of_notMem (fun hx ↦ by
        rcases mem_map.mp hx with ⟨u, -, hu⟩; exact (hxinf_gt _ (hu ▸ hφ_mem u)).ne hu),
        card_map, e.2]⟩
  have hχstar_trans : IsTransitiveColoring k χstar := by
    rw [isTransitiveColoring_iff_erase]
    intro s hs hne heq v hv
    let sN : Finset (Fin N) := insert xinf (s.map φ.toEmbedding)
    have hxinf_not : xinf ∉ s.map φ.toEmbedding := fun hx ↦ by
      rcases mem_map.mp hx with ⟨u, -, hu⟩; exact (hxinf_gt _ (hu ▸ hφ_mem u)).ne hu
    have hsNcard : sN.card = (k + 1) + 1 := by
      rw [card_insert_of_notMem hxinf_not, card_map, hs]
    have hsNne : sN.Nonempty := insert_nonempty _ _
    have hmaxN : sN.max' hsNne = xinf := by
      apply le_antisymm
      · simp only [max'_le_iff, sN, mem_insert, mem_map]
        rintro y (rfl | ⟨u, -, rfl⟩)
        · exact le_rfl
        · exact (hxinf_gt _ (hφ_mem u)).le
      · exact le_max' sN xinf (mem_insert_self _ _)
    have hminN : sN.min' hsNne = φ (s.min' hne) := by
      apply le_antisymm
      · exact min'_le sN _ (mem_insert_of_mem (mem_map_of_mem _ (min'_mem s hne)))
      · simp only [le_min'_iff, sN, mem_insert, mem_map]
        rintro y (rfl | ⟨u, hu, rfl⟩)
        · exact (hxinf_gt _ (hφ_mem (s.min' hne))).le
        · exact φ.monotone (min'_le s u hu)
    have hK_max : sN.erase (sN.max' hsNne) = s.map φ.toEmbedding := by
      rw [hmaxN]; exact erase_insert hxinf_not
    have hK_min : sN.erase (sN.min' hsNne) =
        insert xinf ((s.erase (s.min' hne)).map φ.toEmbedding) := by
      rw [hminN]; dsimp only [sN]
      rw [erase_insert_of_ne (hxinf_gt _ (hφ_mem (s.min' hne))).ne', map_erase]; rfl
    have hK_v : sN.erase (φ v) = insert xinf ((s.erase v).map φ.toEmbedding) := by
      dsimp only [sN]; rw [erase_insert_of_ne (hxinf_gt _ (hφ_mem v)).ne', map_erase]; rfl
    have hmax_compat :
        c ⟨s.map φ.toEmbedding, by rw [card_map, hs]⟩ =
          χstar ⟨s.erase (s.max' hne),
            by rw [card_erase_of_mem (max'_mem s hne), hs]; omega⟩ := by
      let K := (s.erase (s.max' hne)).map φ.toEmbedding
      have hKsub : K ⊆ A := fun x hx ↦ by rcases mem_map.mp hx with ⟨u, -, rfl⟩; exact hφ_mem u
      have hKcard : K.card = k := by
        rw [card_map, card_erase_of_mem (max'_mem s hne), hs]; omega
      have hKx : ∀ a ∈ K, a < φ (s.max' hne) := fun a ha ↦ by
        rcases mem_map.mp ha with ⟨u, hu, rfl⟩
        exact φ.strictMono (lt_of_le_of_ne (le_max' s u (erase_subset _ _ hu)) (mem_erase.mp hu).1)
      have hKy : ∀ a ∈ K, a < xinf := fun a ha ↦ hxinf_gt a (hKsub ha)
      have hKeq : insert (φ (s.max' hne)) K = s.map φ.toEmbedding := by
        have hins : insert (φ (s.max' hne)) ((s.erase (s.max' hne)).map φ.toEmbedding) =
            (insert (s.max' hne) (s.erase (s.max' hne))).map φ.toEmbedding := by
          rw [map_insert]; rfl
        rw [hins, insert_erase (max'_mem s hne)]
      exact (congrArg c (Subtype.ext hKeq.symm)).trans
        (hcompat K hKsub hKcard (φ (s.max' hne)) xinf (mem_union_left X (hφ_mem _))
          (mem_union_right A hxinf_X) hKx hKy)
    have heqN : c ⟨sN.erase (sN.max' hsNne),
          by have := card_erase_add_one (max'_mem sN hsNne); omega⟩ =
        c ⟨sN.erase (sN.min' hsNne),
          by have := card_erase_add_one (min'_mem sN hsNne); omega⟩ := by
      have h1 : c ⟨sN.erase (sN.max' hsNne),
            by have := card_erase_add_one (max'_mem sN hsNne); omega⟩ =
          c ⟨s.map φ.toEmbedding, by rw [card_map, hs]⟩ :=
        congrArg c (Subtype.ext hK_max)
      have h2 : c ⟨sN.erase (sN.min' hsNne),
            by have := card_erase_add_one (min'_mem sN hsNne); omega⟩ =
          χstar ⟨s.erase (s.min' hne),
            by rw [card_erase_of_mem (min'_mem s hne), hs]; omega⟩ :=
        congrArg c (Subtype.ext hK_min)
      exact h1.trans (hmax_compat.trans (heq.trans h2.symm))
    have hφv : φ v ∈ sN := mem_insert_of_mem (mem_map_of_mem φ.toEmbedding hv)
    have hres := (isTransitiveColoring_iff_erase.mp hc) sN hsNcard hsNne heqN (φ v) hφv
    have h1 : χstar ⟨s.erase v, by rw [card_erase_of_mem hv, hs]; omega⟩ =
        c ⟨sN.erase (φ v), by have := card_erase_add_one hφv; omega⟩ :=
      congrArg c (Subtype.ext hK_v.symm)
    have h2 : c ⟨sN.erase (sN.max' hsNne),
          by have := card_erase_add_one (max'_mem sN hsNne); omega⟩ =
        χstar ⟨s.erase (s.max' hne),
          by rw [card_erase_of_mem (max'_mem s hne), hs]; omega⟩ :=
      (congrArg c (Subtype.ext hK_max)).trans hmax_compat
    exact h1.trans (hres.trans h2)
  have hRM : IsTransitiveRamsey₂ k (Fin M) n n := isTransitiveRamsey₂_transitiveRamsey₂ k n n
  have hcompat_lift : ∀ (K : Finset (Fin N)), K ⊆ A → ∀ (hKcard : K.card = k)
      (x y : Fin N), x ∈ A → y = xinf →
      ∀ (hKx : ∀ a ∈ K, a < x) (hKy : ∀ a ∈ K, a < y),
      c ⟨insert x K, by rw [card_insert_of_notMem (fun hxK ↦ (hKx x hxK).false), hKcard]⟩ =
        c ⟨insert y K, by rw [card_insert_of_notMem (fun hyK ↦ (hKy y hyK).false), hKcard]⟩ :=
    fun K hKsub hKcard x y hx hy hKx hKy ↦
      hcompat K hKsub hKcard x y (mem_union_left X hx) (mem_union_right A (hy ▸ hxinf_X)) hKx hKy
  rcases isTransitiveRamsey₂_iff.mp hRM χstar hχstar_trans with
    ⟨S0, hS0card, hS0mono⟩ | ⟨T0, hT0card, hT0mono⟩
  · have h := uniformMono_lift_succ hxinf_gt hcompat_lift hφ_mem (fun _ _ ↦ rfl) hS0card hS0mono
    exact Or.inl ⟨S0.map φ.toEmbedding, h.1, h.2⟩
  · have h := uniformMono_lift_succ hxinf_gt hcompat_lift hφ_mem (fun _ _ ↦ rfl) hT0card hT0mono
    exact Or.inr ⟨T0.map φ.toEmbedding, h.1, h.2⟩

/-- **Transitive Erdős–Rado step-down bound** (Eq. (1)): for all `1 ≤ k` and `n : ℕ`,
`transitiveRamsey₂ (k + 1) n n ≤ 2 ^ (transitiveRamsey₂ k n n ^ k)`. -/
theorem transitiveRamsey₂_succ_le_two_pow {k n : ℕ} (hk : 1 ≤ k) :
    transitiveRamsey₂ (k + 1) n n ≤ 2 ^ (transitiveRamsey₂ k n n ^ k) := by
  by_cases hkn : k ≤ n
  · exact transitiveRamsey₂_succ_le_two_pow_of_le hk hkn
  · have hn_lt : n < k := not_le.mp hkn
    rw [transitiveRamsey₂_eq_min_of_lt (Or.inl (by omega)), min_self]
    have hM : n ≤ transitiveRamsey₂ k n n := le_transitiveRamsey₂_self k n
    rcases eq_or_ne (transitiveRamsey₂ k n n) 0 with h0 | hne0
    · have hn0 : n = 0 := by omega
      rw [hn0]; exact Nat.zero_le _
    · have hpow : transitiveRamsey₂ k n n ≤ transitiveRamsey₂ k n n ^ k := by
        simpa using Nat.pow_le_pow_right (by omega : 1 ≤ transitiveRamsey₂ k n n) hk
      exact hM.trans (hpow.trans Nat.lt_two_pow_self.le)

private lemma mul_le_pow_self {m a : ℕ} (hm : 1 ≤ m) (ha : 2 ≤ a) : m * a ≤ a ^ m := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction m' with
  | zero => simp
  | succ m' ih =>
    have hpow : a ≤ a ^ (m' + 1) := by
      simpa using Nat.pow_le_pow_right (by omega : 1 ≤ a) (by omega : 1 ≤ m' + 1)
    calc (m' + 1 + 1) * a = (m' + 1) * a + a := by ring
      _ ≤ a ^ (m' + 1) + a ^ (m' + 1) := Nat.add_le_add (ih (by omega)) hpow
      _ = 2 * a ^ (m' + 1) := by ring
      _ ≤ a * a ^ (m' + 1) := Nat.mul_le_mul_right _ ha
      _ = a ^ (m' + 1 + 1) := by rw [← pow_succ' a (m' + 1)]

private lemma tower_succ_of_one_le {k : ℕ} (hk : 1 ≤ k) (x : ℕ) :
    tower (k + 1) x = 2 ^ tower k x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact tower_succ_succ m x

private lemma mul_tower_le {k m x : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hx : 1 ≤ x) :
    m * tower k x ≤ tower k (m * x) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction k' with
  | zero => simp
  | succ k' ih =>
    have htwr1 : 1 ≤ tower (k' + 1) x := tower_pos hx
    have ha2 : 2 ≤ 2 ^ tower (k' + 1) x := by
      simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) htwr1
    calc m * tower (k' + 2) x
        = m * 2 ^ tower (k' + 1) x := by rw [tower_succ_succ]
      _ ≤ (2 ^ tower (k' + 1) x) ^ m := mul_le_pow_self hm ha2
      _ = 2 ^ (m * tower (k' + 1) x) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ tower (k' + 1) (m * x) := Nat.pow_le_pow_right (by norm_num) (ih (by omega))
      _ = tower (k' + 2) (m * x) := (tower_succ_succ k' (m * x)).symm

private lemma tower_pow_succ_le {k x : ℕ} (hk : 1 ≤ k) (hx : 1 ≤ x) :
    tower (k + 1) x ^ (k + 2) ≤ tower (k + 1) ((k + 2) * x) := by
  rw [tower_succ_of_one_le hk, tower_succ_of_one_le hk, ← pow_mul, mul_comm (tower k x)]
  exact Nat.pow_le_pow_right (by norm_num) (mul_tower_le hk (by omega) hx)

/-- **Iterated-exponential tower bound for transitive Ramsey numbers** (Section 3, Theorem 1.4):
for every `k ≥ 2`, there exists a constant `C ≥ 1` such that
`transitiveRamsey₂ (k + 1) n n ≤ tower k (C * n)` for all `n : ℕ`. -/
theorem transitiveRamsey₂_succ_le_tower {k : ℕ} (hk : 2 ≤ k) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, transitiveRamsey₂ (k + 1) n n ≤ tower k (C * n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
    refine ⟨2, by omega, fun n ↦ ?_⟩
    calc transitiveRamsey₂ (2 + 1) n n ≤ 4 ^ n := transitiveRamsey₂_three_self n
      _ = 2 ^ (2 * n) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      _ = tower 2 (2 * n) := by rw [tower_succ_succ 0, tower_one]
  | succ m ih =>
    obtain ⟨C, hC1, hCn⟩ := ih (by omega)
    refine ⟨(m + 3) * C, Nat.mul_pos (by omega) hC1, fun n ↦ ?_⟩
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [transitiveRamsey₂_eq_min_of_lt (Or.inl (by omega)), min_self]; exact Nat.zero_le _
    · have hx1 : 1 ≤ C * n := Nat.mul_pos hC1 (by omega)
      calc transitiveRamsey₂ (m + 3 + 1) n n
          ≤ 2 ^ (transitiveRamsey₂ (m + 3) n n ^ (m + 3)) :=
            transitiveRamsey₂_succ_le_two_pow (by omega)
        _ ≤ 2 ^ (tower (m + 2) (C * n) ^ (m + 3)) :=
            Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_left (hCn n) _)
        _ ≤ 2 ^ tower (m + 2) ((m + 3) * (C * n)) :=
            Nat.pow_le_pow_right (by norm_num)
              (tower_pow_succ_le (k := m + 1) (by omega) hx1)
        _ = tower (m + 3) ((m + 3) * C * n) := by
            rw [tower_succ_of_one_le (k := m + 2) (by omega), mul_assoc]

end Papers.arxiv_1111_3824
