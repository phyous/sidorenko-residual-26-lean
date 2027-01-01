/- Copyright (c) 2026. Apache-2.0; see LICENSE and NOTICE. -/
/- Modified January 1, 2027 from Priyam Awasthi's SpansBridge.lean
(c326ddc2c43c13a4cdb2691b86031a6d9533a29a), Apache-2.0. See NOTICE.
Adapted to a new order and isolated a corrected basis count. -/
import OAI.Combinatorics.Sidorenko.Spans
import Sidorenko.Order
namespace SidorenkoSpansBridge

open Module Submodule
open scoped BigOperators
open OAI.SidorenkoCounterexample

/-! ## Section 1: Exact correspondence between `Sidorenko.allowed` and `pairVertices` -/

def pairToFinset (e : Sidorenko.Pair) : Finset (Fin 13) := {e.1, e.2}

/-- Maps each of the 28 separation-1 pairs in `Sidorenko.allowed` to its index in
`OAI.SidorenkoCounterexample.pairVertices : Fin 33 → Finset (Fin 13)`. -/
def pairIndex : Sidorenko.Pair → Fin 33
  | (1, 3) => 6
  | (1, 9) => 9
  | (3, 11) => 13
  | (1, 7) => 19
  | (1, 10) => 11
  | (1, 12) => 15
  | (3, 4) => 8
  | (3, 10) => 12
  | (4, 9) => 10
  | (4, 11) => 14
  | (6, 11) => 29
  | (8, 9) => 18
  | (8, 11) => 22
  | (9, 12) => 16
  | (10, 11) => 21
  | (0, 9) => 3
  | (0, 3) => 1
  | (5, 11) => 27
  | (2, 9) => 4
  | (0, 1) => 5
  | (2, 3) => 2
  | (7, 10) => 20
  | (2, 4) => 7
  | (8, 12) => 24
  | (6, 12) => 31
  | (6, 8) => 28
  | (6, 7) => 30
  | (5, 7) => 25
  | _ => 0

theorem pairIndex_spec : ∀ e ∈ Sidorenko.allowed,
    pairVertices (pairIndex e) = pairToFinset e := by
  intro e he
  simp only [Sidorenko.allowed, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem pairIndex_sep_one : ∀ e ∈ Sidorenko.allowed,
    separationCount (pairIndex e) = 1 := by
  intro e he
  simp only [Sidorenko.allowed, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem pairIndex_injective_on_allowed :
    ∀ e ∈ Sidorenko.allowed, ∀ f ∈ Sidorenko.allowed,
      pairIndex e = pairIndex f → e = f := by
  intro e he f hf heq
  have hset : pairToFinset e = pairToFinset f := by
    rw [← pairIndex_spec e he, ← pairIndex_spec f hf, heq]
  have hse := Sidorenko.allowed_member_sorted e he
  have hsf := Sidorenko.allowed_member_sorted f hf
  have hmem1 : e.1 ∈ pairToFinset f := hset ▸ (by simp [pairToFinset])
  have hmem2 : e.2 ∈ pairToFinset f := hset ▸ (by simp [pairToFinset])
  simp only [pairToFinset, Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
  rcases e with ⟨a, b⟩; rcases f with ⟨c, d⟩
  change a < b at hse; change c < d at hsf
  simp only [Prod.mk.injEq]
  rcases hmem1 with rfl | rfl <;> rcases hmem2 with h | h
  · exfalso; dsimp only at h; rw [h] at hse; exact Nat.lt_irrefl _ hse
  · exact ⟨rfl, h⟩
  · exfalso; dsimp only at h; rw [h] at hse; exact Nat.lt_asymm hse hsf
  · exfalso; dsimp only at h; rw [h] at hse; exact Nat.lt_irrefl _ hse

theorem allowed_covers_sep_one : ∀ i : Fin 33,
    separationCount i = 1 → ∃ e ∈ Sidorenko.allowed, pairIndex e = i := by
  intro i hi
  fin_cases i <;>
    first
    | (exfalso; revert hi; decide)
    | (exact ⟨(0, 3), by decide, by decide⟩)
    | (exact ⟨(2, 3), by decide, by decide⟩)
    | (exact ⟨(0, 9), by decide, by decide⟩)
    | (exact ⟨(2, 9), by decide, by decide⟩)
    | (exact ⟨(0, 1), by decide, by decide⟩)
    | (exact ⟨(1, 3), by decide, by decide⟩)
    | (exact ⟨(2, 4), by decide, by decide⟩)
    | (exact ⟨(3, 4), by decide, by decide⟩)
    | (exact ⟨(1, 9), by decide, by decide⟩)
    | (exact ⟨(4, 9), by decide, by decide⟩)
    | (exact ⟨(1, 10), by decide, by decide⟩)
    | (exact ⟨(3, 10), by decide, by decide⟩)
    | (exact ⟨(3, 11), by decide, by decide⟩)
    | (exact ⟨(4, 11), by decide, by decide⟩)
    | (exact ⟨(1, 12), by decide, by decide⟩)
    | (exact ⟨(9, 12), by decide, by decide⟩)
    | (exact ⟨(8, 9), by decide, by decide⟩)
    | (exact ⟨(1, 7), by decide, by decide⟩)
    | (exact ⟨(7, 10), by decide, by decide⟩)
    | (exact ⟨(10, 11), by decide, by decide⟩)
    | (exact ⟨(8, 11), by decide, by decide⟩)
    | (exact ⟨(8, 12), by decide, by decide⟩)
    | (exact ⟨(5, 7), by decide, by decide⟩)
    | (exact ⟨(5, 11), by decide, by decide⟩)
    | (exact ⟨(6, 8), by decide, by decide⟩)
    | (exact ⟨(6, 11), by decide, by decide⟩)
    | (exact ⟨(6, 7), by decide, by decide⟩)
    | (exact ⟨(6, 12), by decide, by decide⟩)

theorem touches_iff_mem_pairVertices (e : Sidorenko.Pair) (he : e ∈ Sidorenko.allowed)
    (a : Fin 13) :
    Sidorenko.touches a e = true ↔ a ∈ pairVertices (pairIndex e) := by
  rw [pairIndex_spec e he]
  simp [Sidorenko.touches, pairToFinset]

theorem mem_incidentPairs_iff_touches (e : Sidorenko.Pair) (he : e ∈ Sidorenko.allowed)
    (a : Fin 13) :
    pairIndex e ∈ incidentPairs a ↔ Sidorenko.touches a e = true := by
  rw [incidentPairs, Finset.mem_filter]
  simp [touches_iff_mem_pairVertices e he a]

/-- `separationExcess h = 0` (proven on all surviving profiles in
`OAI.SidorenkoCounterexample.uniform_tail_dichotomy`) forces `h` to vanish outside
the 28 separation-1 pairs. -/
theorem support_of_separationExcess_zero (h : Fin 33 → ℕ)
    (hz : separationExcess h = 0) :
    ∀ i : Fin 33, separationCount i = 1 ∨ h i = 0 := by
  have hterm_nn (i : Fin 33) :
      0 ≤ ((separationCount i : ℝ) - 1) / 6 * triangular (h i) := by
    have hi : (1 : ℝ) ≤ separationCount i := by exact_mod_cast separationCount_pos i
    exact mul_nonneg (by linarith) (triangular_nonneg (Nat.cast_nonneg _))
  have hall : ∀ i ∈ (Finset.univ : Finset (Fin 33)),
      ((separationCount i : ℝ) - 1) / 6 * triangular (h i) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hterm_nn i)).mp hz
  intro i
  by_cases hs : separationCount i = 1
  · exact Or.inl hs
  · right
    have hs2 : 2 ≤ separationCount i := by
      have hp := separationCount_pos i
      omega
    have hcoeff : ((separationCount i : ℝ) - 1) / 6 ≠ 0 := by
      have hsr : (2 : ℝ) ≤ separationCount i := by exact_mod_cast hs2
      linarith
    have hzero := hall i (Finset.mem_univ i)
    have htri : triangular (h i) = 0 := (mul_eq_zero.mp hzero).resolve_left hcoeff
    by_contra hne
    exact (ne_of_gt (triangular_pos (by exact_mod_cast Nat.pos_of_ne_zero hne))) htri

/-! ## Section 2: `Fintype` instance on `Sidorenko.Kind` and `StepSig` -/

def kindToFin5 : Sidorenko.Kind → Fin 5
  | .global => 0
  | .quiet  => 1
  | .left   => 2
  | .right  => 3
  | .both   => 4

def fin5ToKind : Fin 5 → Sidorenko.Kind
  | 0 => .global
  | 1 => .quiet
  | 2 => .left
  | 3 => .right
  | 4 => .both

def kindEquivFin5 : Sidorenko.Kind ≃ Fin 5 where
  toFun := kindToFin5
  invFun := fin5ToKind
  left_inv k := by cases k <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype Sidorenko.Kind := Fintype.ofEquiv (Fin 5) kindEquivFin5.symm

theorem card_kind : Fintype.card Sidorenko.Kind = 5 :=
  Fintype.card_congr kindEquivFin5

abbrev StepSig := Sidorenko.Kind × Fin 13

theorem card_stepSig : Fintype.card StepSig = 65 := by
  rw [Fintype.card_prod, card_kind, Fintype.card_fin]

/-! ## Section 3: Exact `GL₂(𝔽_q)` ordered-basis count for `q ≥ 3` -/

theorem three_le_card_of_two_ne_zero {K : Type*} [Field K] [Fintype K]
    (h2 : (2 : K) ≠ 0) : 3 ≤ Fintype.card K := by
  classical
  have h01 : ({0, 1} : Finset K).card = 2 := by simp
  have hle : 2 ≤ Fintype.card K := by
    rw [← h01]
    exact Finset.card_le_univ _
  by_contra hlt
  have heq : Fintype.card K = 2 := by omega
  have huniv : ({0, 1} : Finset K) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [h01, heq])
  have hmem : (2 : K) ∈ ({0, 1} : Finset K) := by
    rw [huniv]
    exact Finset.mem_univ _
  rcases Finset.mem_insert.mp hmem with h20 | h21
  · exact h2 h20
  · have h10 : (1 : K) = 0 := by
      have h' : (1 : K) + 1 = 1 := by
        simpa [one_add_one_eq_two] using Finset.mem_singleton.mp h21
      exact add_left_cancel (h'.trans (add_zero (1 : K)).symm)
    exact one_ne_zero h10

section OrderedBasisCount
variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]

/-- An ordered basis `(u, w)` of a 2-dimensional subspace `H`. -/
abbrev OrderedBasis (H : Submodule K E) :=
  {p : E × E // p.1 ∈ H ∧ p.2 ∈ H ∧ p.1 ≠ 0 ∧ p.2 ∉ (K ∙ p.1)}

theorem orderedBasis_span_eq {H : Submodule K E} (hH : finrank K H = 2)
    (p : OrderedBasis H) :
    (K ∙ p.val.1) ⊔ (K ∙ p.val.2) = H := by
  have hle : (K ∙ p.val.1) ⊔ (K ∙ p.val.2) ≤ H :=
    sup_le ((span_singleton_le_iff_mem _ _).mpr p.property.1)
      ((span_singleton_le_iff_mem _ _).mpr p.property.2.1)
  have hdim : finrank K ↥((K ∙ p.val.1) ⊔ (K ∙ p.val.2) : Submodule K E) = 2 := by
    rw [sup_comm, Sidorenko.finrank_insert, finrank_span_singleton p.property.2.2.1]
    simp [Sidorenko.indicator, p.property.2.2.2]
  exact Submodule.eq_of_le_of_finrank_eq hle (hdim.trans hH.symm)

theorem natCard_submodule_eq_pow [Fintype K] [Finite E] (S : Submodule K E) :
    Nat.card S = Fintype.card K ^ finrank K S := by
  rw [Module.natCard_eq_pow_finrank (K := K) (V := S), Nat.card_eq_fintype_card]

theorem natCard_sdiff_submodule [Fintype K] [Finite E] {H S : Submodule K E}
    (hSH : S ≤ H) :
    Nat.card {y : E // y ∈ H ∧ y ∉ S} =
      Fintype.card K ^ finrank K H - Fintype.card K ^ finrank K S := by
  classical
  have hpart : Nat.card H = Nat.card {y : H // y.val ∈ S} + Nat.card {y : H // y.val ∉ S} :=
    (Nat.card_congr (Equiv.sumCompl (fun y : H => y.val ∈ S))).symm.trans Nat.card_sum
  have hsub : Nat.card {y : H // y.val ∈ S} = Nat.card S :=
    Nat.card_congr
      { toFun := fun y => ⟨y.val.val, y.property⟩
        invFun := fun y => ⟨⟨y.val, hSH y.property⟩, y.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hcomp : Nat.card {y : E // y ∈ H ∧ y ∉ S} = Nat.card {y : H // y.val ∉ S} :=
    Nat.card_congr
      { toFun := fun y => ⟨⟨y.val, y.property.1⟩, y.property.2⟩
        invFun := fun y => ⟨y.val.val, y.val.property, y.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [hcomp]
  rw [natCard_submodule_eq_pow H, hsub, natCard_submodule_eq_pow S] at hpart
  omega

theorem orderedBasis_card [Fintype K] [Finite E] {H : Submodule K E}
    (hH : finrank K H = 2) :
    Nat.card (OrderedBasis H) =
      (Fintype.card K ^ 2 - 1) * (Fintype.card K ^ 2 - Fintype.card K) := by
  classical
  let e : OrderedBasis H ≃
      Σ u : {x : E // x ∈ H ∧ x ∉ (⊥ : Submodule K E)},
        {y : E // y ∈ H ∧ y ∉ (K ∙ u.val)} :=
    { toFun := fun p =>
        ⟨⟨p.val.1, p.property.1, by simpa using p.property.2.2.1⟩,
         ⟨p.val.2, p.property.2.1, p.property.2.2.2⟩⟩
      invFun := fun q =>
        ⟨(q.1.val, q.2.val), q.1.property.1, q.2.property.1,
         by simpa using q.1.property.2, q.2.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e]
  let _ : Fintype E := Fintype.ofFinite E
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hfiber (u : {x : E // x ∈ H ∧ x ∉ (⊥ : Submodule K E)}) :
      Fintype.card {y : E // y ∈ H ∧ y ∉ (K ∙ u.val)} =
        Fintype.card K ^ 2 - Fintype.card K := by
    rw [← Nat.card_eq_fintype_card]
    have hle : (K ∙ u.val) ≤ H := (span_singleton_le_iff_mem _ _).mpr u.property.1
    have hne : u.val ≠ 0 := by simpa using u.property.2
    rw [natCard_sdiff_submodule hle, hH, finrank_span_singleton hne, pow_one]
  simp_rw [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hfirst : Fintype.card {x : E // x ∈ H ∧ x ∉ (⊥ : Submodule K E)} =
      Fintype.card K ^ 2 - 1 := by
    rw [← Nat.card_eq_fintype_card, natCard_sdiff_submodule (bot_le : (⊥ : Submodule K E) ≤ H),
      hH, finrank_bot, pow_zero]
  rw [hfirst]

theorem orderedBasis_card_lower [Fintype K] [Finite E] (h2 : (2 : K) ≠ 0)
    {H : Submodule K E} (hH : finrank K H = 2) :
    (Fintype.card K : ℝ) ^ 4 / 2 ≤ (Nat.card (OrderedBasis H) : ℝ) := by
  have hq3N : 3 ≤ Fintype.card K := three_le_card_of_two_ne_zero h2
  have hq3 : (3 : ℝ) ≤ Fintype.card K := by exact_mod_cast hq3N
  rw [orderedBasis_card hH, Nat.cast_mul,
    Nat.cast_sub (show 1 ≤ Fintype.card K ^ 2 by nlinarith),
    Nat.cast_sub (show Fintype.card K ≤ Fintype.card K ^ 2 by nlinarith)]
  push_cast
  have hfac : 0 ≤ ((Fintype.card K : ℝ) - 3) *
      ((Fintype.card K : ℝ) ^ 2 + (Fintype.card K : ℝ) + 1) :=
    mul_nonneg (sub_nonneg.mpr hq3) (by positivity)
  nlinarith

end OrderedBasisCount

/-! ## Section 4: Active pairs, `spanPrefix` helpers, and valid basis encoding -/

def activePairs (h : Fin 33 → ℕ) : List Sidorenko.Pair :=
  Sidorenko.allowed.filter fun e => h (pairIndex e) == 2

theorem activePairs_mem_allowed {h : Fin 33 → ℕ} {e : Sidorenko.Pair}
    (he : e ∈ activePairs h) : e ∈ Sidorenko.allowed :=
  (List.mem_filter.mp he).1

theorem activePairs_h_eq_two {h : Fin 33 → ℕ} {e : Sidorenko.Pair}
    (he : e ∈ activePairs h) : h (pairIndex e) = 2 := by
  simpa using (List.mem_filter.mp he).2

theorem activePairs_nodup (h : Fin 33 → ℕ) : (activePairs h).Nodup :=
  Sidorenko.allowed_nodup.filter _

theorem activePairs_length_le (h : Fin 33 → ℕ) : (activePairs h).length ≤ 28 :=
  (List.length_filter_le _ _).trans_eq Sidorenko.allowed_length

def slotEdges (h : Fin 33 → ℕ) : List Sidorenko.Pair :=
  (activePairs h).flatMap fun e => [e, e]

theorem slotEdges_length (h : Fin 33 → ℕ) :
    (slotEdges h).length = 2 * (activePairs h).length := by
  unfold slotEdges
  induction activePairs h with
  | nil => simp
  | cons e es ih =>
    simp [List.flatMap_cons, ih]
    omega

theorem slotEdges_mem_allowed {h : Fin 33 → ℕ} {e : Sidorenko.Pair}
    (he : e ∈ slotEdges h) : e ∈ Sidorenko.allowed := by
  unfold slotEdges at he
  rcases List.mem_flatMap.mp he with ⟨f, hf, hmem⟩
  simp at hmem
  rcases hmem with rfl | rfl <;> exact activePairs_mem_allowed hf

section SpanHelpers
variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]

theorem mem_spanPrefix_of_mem {p : Sidorenko.Pair → Bool} {xs : List (Sidorenko.Entry E)}
    {e : Sidorenko.Pair} {x : E} (hmem : (e, x) ∈ xs) (hp : p e = true) :
    x ∈ Sidorenko.spanPrefix K p xs := by
  induction xs with
  | nil => cases hmem
  | cons ex xs ih =>
    obtain ⟨f, y⟩ := ex
    simp only [List.mem_cons] at hmem
    cases hpf : p f with
    | true =>
      simp only [Sidorenko.spanPrefix, hpf, ite_true]
      rcases hmem with heq | htail
      · cases heq
        exact mem_sup_left (mem_span_singleton_self x)
      · exact mem_sup_right (ih htail)
    | false =>
      simp only [Sidorenko.spanPrefix, hpf, Bool.false_eq_true, ite_false]
      rcases hmem with heq | htail
      · cases heq; rw [hp] at hpf; cases hpf
      · exact ih htail

theorem spanPrefix_le_of_forall {p : Sidorenko.Pair → Bool} {xs : List (Sidorenko.Entry E)}
    {S : Submodule K E} (h : ∀ e x, (e, x) ∈ xs → p e = true → x ∈ S) :
    Sidorenko.spanPrefix K p xs ≤ S := by
  induction xs with
  | nil => exact bot_le
  | cons ex xs ih =>
    obtain ⟨f, y⟩ := ex
    cases hpf : p f with
    | true =>
      simp only [Sidorenko.spanPrefix, hpf, ite_true]
      exact sup_le
        ((span_singleton_le_iff_mem _ _).mpr (h f y List.mem_cons_self hpf))
        (ih (fun e x hm hp => h e x (List.mem_cons_of_mem _ hm) hp))
    | false =>
      simp only [Sidorenko.spanPrefix, hpf, Bool.false_eq_true, ite_false]
      exact ih (fun e x hm hp => h e x (List.mem_cons_of_mem _ hm) hp)

theorem flatMap_pairSlots_filter (es : List Sidorenko.Pair) (p : Sidorenko.Pair → Bool)
    (basis : Sidorenko.Pair → Option (E × E))
    (hnone : ∀ e ∈ es, p e = false → basis e = none) :
    es.flatMap (Sidorenko.pairSlots basis) =
      (es.filter p).flatMap (Sidorenko.pairSlots basis) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases hp : p e with
    | true =>
      simp [List.flatMap_cons, List.filter_cons, hp,
        ih (fun f hf => hnone f (List.mem_cons_of_mem _ hf))]
    | false =>
      have hb := hnone e List.mem_cons_self hp
      simp [List.flatMap_cons, List.filter_cons, hp, Sidorenko.pairSlots, hb,
        ih (fun f hf => hnone f (List.mem_cons_of_mem _ hf))]

theorem flatMap_pairSlots_map_fst (es : List Sidorenko.Pair)
    (basis : Sidorenko.Pair → Option (E × E))
    (hsome : ∀ e ∈ es, (basis e).isSome = true) :
    (es.flatMap (Sidorenko.pairSlots basis)).map Prod.fst = es.flatMap (fun e => [e, e]) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have he := hsome e List.mem_cons_self
    cases hb : basis e with
    | none => simp [hb] at he
    | some vw =>
      obtain ⟨u, w⟩ := vw
      simp [List.flatMap_cons, Sidorenko.pairSlots, hb,
        ih (fun f hf => hsome f (List.mem_cons_of_mem _ hf))]

theorem flatMap_pairSlots_inj {es : List Sidorenko.Pair} (hnodup : es.Nodup)
    {b₁ b₂ : Sidorenko.Pair → Option (E × E)}
    (hsame : ∀ e ∈ es, (b₁ e).isSome = (b₂ e).isSome)
    (heq : es.flatMap (Sidorenko.pairSlots b₁) = es.flatMap (Sidorenko.pairSlots b₂)) :
    ∀ e ∈ es, b₁ e = b₂ e := by
  induction es with
  | nil => intro e he; cases he
  | cons f fs ih =>
    rw [List.nodup_cons] at hnodup
    have hsf := hsame f List.mem_cons_self
    simp only [List.flatMap_cons] at heq
    cases h1 : b₁ f with
    | none =>
      cases h2 : b₂ f with
      | none =>
        simp only [Sidorenko.pairSlots, h1, h2, List.nil_append] at heq
        intro e he
        rcases List.mem_cons.mp he with rfl | hmem
        · exact h1.trans h2.symm
        · exact ih hnodup.2 (fun g hg => hsame g (List.mem_cons_of_mem _ hg)) heq e hmem
      | some vw => simp [h1, h2] at hsf
    | some vw₁ =>
      cases h2 : b₂ f with
      | none => simp [h1, h2] at hsf
      | some vw₂ =>
        obtain ⟨u₁, w₁⟩ := vw₁
        obtain ⟨u₂, w₂⟩ := vw₂
        simp only [Sidorenko.pairSlots, h1, h2, List.cons_append, List.nil_append,
          List.cons.injEq, Prod.mk.injEq] at heq
        obtain ⟨⟨_, hu⟩, ⟨_, hw⟩, htail⟩ := heq
        subst hu; subst hw
        intro e he
        rcases List.mem_cons.mp he with rfl | hmem
        · exact h1.trans h2.symm
        · exact ih hnodup.2 (fun g hg => hsame g (List.mem_cons_of_mem _ hg)) htail e hmem

/-- Reconstruct the `i`-th pair subspace from a reversed-chronological entry list. -/
noncomputable def pairSpaceOfEntries (xs : List (Sidorenko.Entry E))
    (i : Fin 33) : Submodule K E :=
  Sidorenko.spanPrefix K (fun e => decide (pairIndex e = i)) xs

theorem incidentSpan_pairSpaceOfEntries_eq (xs : List (Sidorenko.Entry E))
    (hall : ∀ ex ∈ xs, ex.1 ∈ Sidorenko.allowed) (a : Fin 13) :
    incidentSpan (pairSpaceOfEntries (K := K) xs) a =
      Sidorenko.spanPrefix K (Sidorenko.touches a) xs := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i hi
    apply spanPrefix_le_of_forall
    intro e x hmem hidx
    have heq : pairIndex e = i := of_decide_eq_true hidx
    have ha : Sidorenko.touches a e = true :=
      (mem_incidentPairs_iff_touches e (hall (e, x) hmem) a).mp (heq ▸ hi)
    exact mem_spanPrefix_of_mem hmem ha
  · apply spanPrefix_le_of_forall
    intro e x hmem ha
    have hi : pairIndex e ∈ incidentPairs a :=
      (mem_incidentPairs_iff_touches e (hall (e, x) hmem) a).mpr ha
    have hx : x ∈ pairSpaceOfEntries (K := K) xs (pairIndex e) :=
      mem_spanPrefix_of_mem hmem (decide_eq_true rfl)
    exact Finset.le_sup (f := pairSpaceOfEntries (K := K) xs) hi hx

end SpanHelpers

section ProfileBasis
variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
variable (ω : LinearMap.BilinForm K E)

/-- Choice of an ordered basis `(u, w)` on every active pair of `h`. -/
abbrev ValidBasis (h : Fin 33 → ℕ) (L : NonDirectPairProfile ω h) :=
  (e : {e : Sidorenko.Pair // e ∈ activePairs h}) →
    OrderedBasis (pairSpaces ω L.val.val (pairIndex e.val))

noncomputable def toOptionBasis (h : Fin 33 → ℕ) (L : NonDirectPairProfile ω h)
    (b : ValidBasis ω h L) (e : Sidorenko.Pair) : Option (E × E) :=
  if he : e ∈ activePairs h then some (b ⟨e, he⟩).val else none

theorem placed_toOptionBasis_map_fst (h : Fin 33 → ℕ) (L : NonDirectPairProfile ω h)
    (b : ValidBasis ω h L) :
    (Sidorenko.placed (toOptionBasis ω h L b)).map Prod.fst = (slotEdges h).reverse := by
  unfold Sidorenko.placed
  rw [flatMap_pairSlots_filter Sidorenko.allowed
    (fun e => h (pairIndex e) == 2) (toOptionBasis ω h L b)]
  · have hmap := flatMap_pairSlots_map_fst (activePairs h) (toOptionBasis ω h L b)
      (fun e he => by simp [toOptionBasis, he])
    rw [List.map_reverse]
    exact congrArg List.reverse hmap
  · intro e he hfalse
    have hnot : e ∉ activePairs h := by
      intro hm
      have ht := (List.mem_filter.mp hm).2
      rw [hfalse] at ht
      cases ht
    simp [toOptionBasis, hnot]

theorem placedActiveCount_toOptionBasis (h : Fin 33 → ℕ) (L : NonDirectPairProfile ω h)
    (b : ValidBasis ω h L) :
    Sidorenko.placedActiveCount (toOptionBasis ω h L b) = (activePairs h).length := by
  unfold Sidorenko.placedActiveCount activePairs
  have hcongr : ∀ es : List Sidorenko.Pair,
      (∀ e ∈ es, e ∈ Sidorenko.allowed) →
      es.countP (fun e => (toOptionBasis ω h L b e).isSome) =
        es.countP (fun e => h (pairIndex e) == 2) := by
    intro es hes
    induction es with
    | nil => rfl
    | cons e es ih =>
      have hmem := hes e List.mem_cons_self
      have htail := ih (fun f hf => hes f (List.mem_cons_of_mem _ hf))
      have hopt : (toOptionBasis ω h L b e).isSome = (h (pairIndex e) == 2) := by
        by_cases h2 : h (pairIndex e) = 2
        · have hm : e ∈ activePairs h := List.mem_filter.mpr ⟨hmem, by simp [h2]⟩
          simp [toOptionBasis, hm, h2]
        · have hn : e ∉ activePairs h := fun hm => h2 (activePairs_h_eq_two hm)
          simp [toOptionBasis, hn, h2]
      simp only [List.countP_cons, hopt, htail]
  rw [hcongr Sidorenko.allowed (fun _ he => he), List.countP_eq_length_filter]

theorem mem_placed_toOptionBasis_iff (h : Fin 33 → ℕ) (L : NonDirectPairProfile ω h)
    (b : ValidBasis ω h L) (ex : Sidorenko.Entry E) :
    ex ∈ Sidorenko.placed (toOptionBasis ω h L b) ↔
      ∃ he : ex.1 ∈ activePairs h,
        ex.2 = (b ⟨ex.1, he⟩).val.1 ∨ ex.2 = (b ⟨ex.1, he⟩).val.2 := by
  unfold Sidorenko.placed
  rw [List.mem_reverse, List.mem_flatMap]
  constructor
  · rintro ⟨e, _he, hslot⟩
    by_cases hact : e ∈ activePairs h
    · simp [Sidorenko.pairSlots, toOptionBasis, hact] at hslot
      rcases hslot with h1 | h2
      · subst h1; exact ⟨hact, Or.inl rfl⟩
      · subst h2; exact ⟨hact, Or.inr rfl⟩
    · simp [Sidorenko.pairSlots, toOptionBasis, hact] at hslot
  · rintro ⟨hact, hvw⟩
    refine ⟨ex.1, activePairs_mem_allowed hact, ?_⟩
    simp [Sidorenko.pairSlots, toOptionBasis, hact]
    rcases hvw with h1 | h2
    · exact Or.inl (Prod.ext rfl h1)
    · exact Or.inr (Prod.ext rfl h2)

theorem pairSpaceOfEntries_placed_eq (h : Fin 33 → ℕ) (hh : ∀ e, h e = 0 ∨ h e = 2)
    (hsupp : ∀ e, separationCount e = 1 ∨ h e = 0)
    (L : NonDirectPairProfile ω h) (b : ValidBasis ω h L) :
    pairSpaceOfEntries (K := K) (Sidorenko.placed (toOptionBasis ω h L b)) =
      pairSpaces ω L.val.val := by
  funext i
  apply le_antisymm
  · apply spanPrefix_le_of_forall
    intro e x hmem hidx
    have heq : pairIndex e = i := of_decide_eq_true hidx
    obtain ⟨hact, hx⟩ := (mem_placed_toOptionBasis_iff ω h L b (e, x)).mp hmem
    rw [← heq]
    rcases hx with hx1 | hx2
    · dsimp only at hx1; rw [hx1]; exact (b ⟨e, hact⟩).property.1
    · dsimp only at hx2; rw [hx2]; exact (b ⟨e, hact⟩).property.2.1
  · rcases hh i with hi0 | hi2
    · have hbot : pairSpaces ω L.val.val i = ⊥ :=
        Submodule.finrank_eq_zero.mp (by rw [L.val.property i, hi0])
      rw [hbot]; exact bot_le
    · have hsep : separationCount i = 1 :=
        (hsupp i).resolve_right (by omega)
      obtain ⟨e, he, hidx⟩ := allowed_covers_sep_one i hsep
      have hact : e ∈ activePairs h := List.mem_filter.mpr ⟨he, by simp [hidx, hi2]⟩
      have hdim : finrank K (pairSpaces ω L.val.val (pairIndex e)) = 2 := by
        rw [L.val.property (pairIndex e), hidx, hi2]
      have hspan := orderedBasis_span_eq hdim (b ⟨e, hact⟩)
      rw [← hidx, ← hspan]
      apply sup_le
      · rw [span_singleton_le_iff_mem]
        exact mem_spanPrefix_of_mem
          ((mem_placed_toOptionBasis_iff ω h L b (e, (b ⟨e, hact⟩).val.1)).mpr
            ⟨hact, Or.inl rfl⟩)
          (decide_eq_true rfl)
      · rw [span_singleton_le_iff_mem]
        exact mem_spanPrefix_of_mem
          ((mem_placed_toOptionBasis_iff ω h L b (e, (b ⟨e, hact⟩).val.2)).mpr
            ⟨hact, Or.inr rfl⟩)
          (decide_eq_true rfl)

theorem iSup_pairSpaces_eq_spanPrefix (h : Fin 33 → ℕ) (hh : ∀ e, h e = 0 ∨ h e = 2)
    (hsupp : ∀ e, separationCount e = 1 ∨ h e = 0)
    (L : NonDirectPairProfile ω h) (b : ValidBasis ω h L) :
    (⨆ i : Fin 33, pairSpaces ω L.val.val i) =
      Sidorenko.spanPrefix K Sidorenko.allPairs (Sidorenko.placed (toOptionBasis ω h L b)) := by
  rw [← pairSpaceOfEntries_placed_eq ω h hh hsupp L b]
  apply le_antisymm
  · exact iSup_le fun i =>
      Sidorenko.prefix_mono (fun _ _ => rfl) _
  · apply spanPrefix_le_of_forall
    intro e x hmem _
    exact le_iSup (pairSpaceOfEntries (K := K) (Sidorenko.placed (toOptionBasis ω h L b)))
      (pairIndex e) (mem_spanPrefix_of_mem hmem (decide_eq_true rfl))

theorem incidentSpan_pairSpaces_eq_spanPrefix (h : Fin 33 → ℕ)
    (hh : ∀ e, h e = 0 ∨ h e = 2) (hsupp : ∀ e, separationCount e = 1 ∨ h e = 0)
    (L : NonDirectPairProfile ω h) (b : ValidBasis ω h L) (a : Fin 13) :
    incidentSpan (pairSpaces ω L.val.val) a =
      Sidorenko.spanPrefix K (Sidorenko.touches a) (Sidorenko.placed (toOptionBasis ω h L b)) := by
  rw [← pairSpaceOfEntries_placed_eq ω h hh hsupp L b]
  exact incidentSpan_pairSpaceOfEntries_eq _
    (fun ex hex => Sidorenko.placed_member_edge_allowed _ ex hex) a

theorem two_le_activePairs_of_nondirect (h : Fin 33 → ℕ) (hh : ∀ e, h e = 0 ∨ h e = 2)
    (hsupp : ∀ e, separationCount e = 1 ∨ h e = 0) (L : NonDirectPairProfile ω h) :
    2 ≤ (activePairs h).length := by
  by_contra hlt
  have hle1 : (activePairs h).length ≤ 1 := by omega
  have hbot_of_not_act : ∀ i : Fin 33, (∀ e ∈ activePairs h, pairIndex e ≠ i) →
      pairSpaces ω L.val.val i = ⊥ := by
    intro i hnone
    rcases hh i with hi0 | hi2
    · exact Submodule.finrank_eq_zero.mp (by rw [L.val.property i, hi0])
    · exfalso
      have hsep := (hsupp i).resolve_right (by omega)
      obtain ⟨e, he, hidx⟩ := allowed_covers_sep_one i hsep
      have hact : e ∈ activePairs h := List.mem_filter.mpr ⟨he, by simp [hidx, hi2]⟩
      exact hnone e hact hidx
  have hind : iSupIndep (pairSpaces ω L.val.val) := by
    cases hlist : activePairs h with
    | nil =>
      intro i
      rw [hbot_of_not_act i (by simp [hlist])]
      exact disjoint_bot_left
    | cons e es =>
      have henil : es = [] := by
        rw [hlist, List.length_cons] at hle1
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst henil
      intro i
      by_cases hi : i = pairIndex e
      · subst hi
        have hsup_bot : (⨆ j, ⨆ (_ : j ≠ pairIndex e), pairSpaces ω L.val.val j) = ⊥ := by
          apply le_antisymm _ bot_le
          refine iSup_le fun j => iSup_le fun hj => ?_
          rw [hbot_of_not_act j (by simp [hlist]; exact Ne.symm hj)]
        rw [hsup_bot]
        exact disjoint_bot_right
      · rw [hbot_of_not_act i (by simp [hlist]; exact Ne.symm hi)]
        exact disjoint_bot_left
  exact L.property hind

theorem validBasis_card_lower [Fintype K] [Finite E] (h2 : (2 : K) ≠ 0)
    (h : Fin 33 → ℕ) (L : NonDirectPairProfile ω h) :
    (Fintype.card K : ℝ) ^ (4 * (activePairs h).length) /
        (2 : ℝ) ^ (activePairs h).length ≤
      (Nat.card (ValidBasis ω h L) : ℝ) := by
  have hq0 : (0 : ℝ) ≤ Fintype.card K := Nat.cast_nonneg _
  rw [ValidBasis, Nat.card_pi, Nat.cast_prod]
  have hfac (e : {e : Sidorenko.Pair // e ∈ activePairs h}) :
      (Fintype.card K : ℝ) ^ 4 / 2 ≤
        (Nat.card (OrderedBasis (pairSpaces ω L.val.val (pairIndex e.val))) : ℝ) := by
    have hdim : finrank K (pairSpaces ω L.val.val (pairIndex e.val)) = 2 := by
      rw [L.val.property (pairIndex e.val), activePairs_h_eq_two e.property]
    exact orderedBasis_card_lower h2 hdim
  have hprod :
      (∏ _e : {e : Sidorenko.Pair // e ∈ activePairs h}, (Fintype.card K : ℝ) ^ 4 / 2) ≤
        ∏ e : {e : Sidorenko.Pair // e ∈ activePairs h},
          (Nat.card (OrderedBasis (pairSpaces ω L.val.val (pairIndex e.val))) : ℝ) :=
    Finset.prod_le_prod₀
      (fun _ _ => by positivity)
      (fun e _ => hfac e)
  refine le_trans ?_ hprod
  have he : Fintype.card {e : Sidorenko.Pair // e ∈ activePairs h} = (activePairs h).length := by
    rw [Fintype.card_of_subtype (activePairs h).toFinset (by simp), List.toFinset_card_of_nodup (activePairs_nodup h)]
  rw [Finset.prod_const, Finset.card_univ, he, div_pow, ← pow_mul]

/-- Every entry in `placed (toOptionBasis h L b)` lies in `ω.orthogonal (A ⊔ B)`
relative to all earlier entries at its two endpoints. -/
theorem placed_entry_orthogonal (h : Fin 33 → ℕ) (L : NonDirectPairProfile ω h)
    (b : ValidBasis ω h L) :
    ∀ (later : List (Sidorenko.Entry E)) (e : Sidorenko.Pair) (x : E)
      (base : List (Sidorenko.Entry E)),
      later ++ (e, x) :: base = Sidorenko.placed (toOptionBasis ω h L b) →
      x ∈ ω.orthogonal
        (Sidorenko.spanPrefix K (Sidorenko.touches e.1) base ⊔
         Sidorenko.spanPrefix K (Sidorenko.touches e.2) base) := by
  intro later e x base hseq
  have hmem_x : (e, x) ∈ Sidorenko.placed (toOptionBasis ω h L b) := by
    rw [← hseq]; simp
  obtain ⟨he_act, hx_vw⟩ := (mem_placed_toOptionBasis_iff ω h L b (e, x)).mp hmem_x
  have hx_space : x ∈ pairSpaces ω L.val.val (pairIndex e) := by
    rcases hx_vw with hx1 | hx2
    · dsimp only at hx1; rw [hx1]; exact (b ⟨e, he_act⟩).property.1
    · dsimp only at hx2; rw [hx2]; exact (b ⟨e, he_act⟩).property.2.1
  have hhe : e ∈ Sidorenko.allowed := activePairs_mem_allowed he_act
  have hmem_end (a : Fin 13) (ha : Sidorenko.touches a e = true) :
      x ∈ (L.val.val a).val :=
    pairSpaces_le ω L.val.val (pairIndex e) a
      ((touches_iff_mem_pairVertices e hhe a).mp ha) hx_space
  have hspan_le (a : Fin 13) :
      Sidorenko.spanPrefix K (Sidorenko.touches a) base ≤ (L.val.val a).val := by
    apply spanPrefix_le_of_forall
    intro f y hf hfa
    have hmem_y : (f, y) ∈ Sidorenko.placed (toOptionBasis ω h L b) := by
      rw [← hseq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hf)
    obtain ⟨hf_act, hy_vw⟩ := (mem_placed_toOptionBasis_iff ω h L b (f, y)).mp hmem_y
    have hy_space : y ∈ pairSpaces ω L.val.val (pairIndex f) := by
      rcases hy_vw with hy1 | hy2
      · dsimp only at hy1; rw [hy1]; exact (b ⟨f, hf_act⟩).property.1
      · dsimp only at hy2; rw [hy2]; exact (b ⟨f, hf_act⟩).property.2.1
    exact pairSpaces_le ω L.val.val (pairIndex f) a
      ((touches_iff_mem_pairVertices f (activePairs_mem_allowed hf_act) a).mp hfa) hy_space
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  intro v hv
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hv
  rw [map_add, LinearMap.add_apply]
  have h1 : ω u x = 0 := by
    have hxe : x ∈ ω.orthogonal (L.val.val e.1).val := by
      rw [(L.val.val e.1).property]
      exact hmem_end e.1 (by simp [Sidorenko.touches])
    exact hxe u (hspan_le e.1 hu)
  have h2 : ω w x = 0 := by
    have hxe : x ∈ ω.orthogonal (L.val.val e.2).val := by
      rw [(L.val.val e.2).property]
      exact hmem_end e.2 (by simp [Sidorenko.touches])
    exact hxe w (hspan_le e.2 hw)
  rw [h1, h2, add_zero]

end ProfileBasis
end SidorenkoSpansBridge
