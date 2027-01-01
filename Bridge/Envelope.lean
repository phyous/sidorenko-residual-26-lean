/- January 1, 2027. Apache-2.0. See LICENSE and NOTICE. -/
import Bridge.Spaces

namespace StarCount
open Module Submodule OAI.SidorenkoCounterexample
open scoped BigOperators
noncomputable section
open Classical

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
variable {ω : LinearMap.BilinForm K E}

def ind (p : Prop) : ℝ := if p then 1 else 0
theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by simp [ind]; split <;> norm_num

theorem sum_ind {A : Type*} [Fintype A] (p : A → Prop) :
    (∑ x : A, ind (p x)) = (Nat.card {x : A // p x} : ℝ) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  unfold ind
  apply Finset.sum_boole

theorem cover_sum {A T : Type*} [Fintype A] (w : A → ℝ) (ls : List T)
    (f : T → A → ℝ) (E : ℝ)
    (hf : ∀ z ∈ ls, ∀ x, 0 ≤ f z x)
    (hc : ∀ z ∈ ls, (∑ x : A, f z x) ≤ E)
    (hw : ∀ x, w x ≤ 0 ∨ ∃ z ∈ ls, w x ≤ f z x) :
    (∑ x : A, w x) ≤ (ls.length : ℝ)*E := by
  induction ls generalizing w with
  | nil =>
    simp only [List.not_mem_nil, false_and, exists_false, or_false] at hw
    simpa using Finset.sum_nonpos (s := Finset.univ) (fun a _ => hw a)
  | cons a ls ih =>
    have hw' : ∀ x, w x - f a x ≤ 0 ∨ ∃ z ∈ ls, w x - f a x ≤ f z x := by
      intro x
      have h0 := hf a (List.mem_cons_self ..) x
      rcases hw x with hx|⟨z,hz,hx⟩
      · left; linarith
      rcases List.mem_cons.mp hz with rfl|hz
      · left; linarith
      exact Or.inr ⟨z,hz,by linarith⟩
    specialize ih _ (fun z hz => hf z (List.mem_cons_of_mem _ hz))
      (fun z hz => hc z (List.mem_cons_of_mem _ hz)) hw'
    rw [Finset.sum_sub_distrib] at ih
    rw [List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith [hc a (List.mem_cons_self ..)]

variable [Fintype K]
local notation "q" => (Fintype.card K : ℝ)

theorem q_pos (K : Type*) [Field K] [Fintype K] :
    (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)

theorem q_one (K : Type*) [Field K] [Fintype K] :
    (1 : ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)

theorem card_pow [Finite E] (U : Submodule K E) :
    (Nat.card U : ℝ) = q ^ (finrank K U : ℝ) := by
  rw [Module.natCard_eq_pow_finrank (K := K) (V := U), Nat.card_eq_fintype_card,
    Nat.cast_pow,Real.rpow_natCast]

theorem cover_subspaces [Fintype E] (w : E → ℝ) (ls : List (Submodule K E)) (B : ℝ)
    (hw : ∀ x, w x ≤ 0 ∨ ∃ U ∈ ls, x ∈ U ∧ w x ≤ q ^ (B - (finrank K U : ℝ))) :
    (∑ x : E, w x) ≤ (ls.length : ℝ)*q^B := by
  let f (U : Submodule K E) (x : E) := ind (x ∈ U) * q ^ (B - (finrank K U : ℝ))
  apply cover_sum w ls f
  · intro z _ x
    exact mul_nonneg (ind_nonneg _) (Real.rpow_nonneg (q_pos K).le _)
  · intro z _
    unfold f
    rw [← Finset.sum_mul,sum_ind (fun x => x ∈ z)]
    change (Nat.card z : ℝ)*_ ≤ _
    rw [card_pow,← Real.rpow_add (q_pos K)]
    exact le_of_eq (by congr 1; ring)
  · intro x
    rcases hw x with h | ⟨z,hz,hx,h⟩
    · exact Or.inl h
    exact Or.inr ⟨z,hz,by simpa [f,ind,hx] using h⟩

def tension (U : Submodule K E) (ms : List (Lag ω)) :=
  (ms.map (ov U)).sum

theorem tension_le (U : Submodule K E) (x : E) (ms : List (Lag ω)) :
    tension (join U x) ms ≤ tension U ms + ms.length := by
  induction ms with
  | nil => simp [tension]
  | cons m ms ih =>
    unfold tension at *
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,List.length_cons]
    have h := ov_join_le U m x
    omega

theorem tension_eq (U : Submodule K E) (x : E) (ms : List (Lag ω))
    (h : ∀ M ∈ ms, x ∉ U ⊔ M.val) : tension (join U x) ms = tension U ms := by
  unfold tension
  rw [List.map_congr_left (fun M hm => ov_join_eq U M x (h M hm))]

theorem tension_append (U : Submodule K E) (ms ns : List (Lag ω)) :
    tension U (ms++ns) = tension U ms + tension U ns := by simp [tension]

theorem tension_cons (U : Submodule K E) (L : Lag ω) (ms : List (Lag ω)) :
    tension U (L::ms) = ov U L + tension U ms := by simp [tension]

def base (D j : ℕ) : ℝ := -(D:ℝ)*j + (j : ℝ)*(j-1 : ℝ)/2

def price (D : ℕ) (U : Submodule K E) (ms : List (Lag ω)) (b : ℕ) : ℝ :=
  base D (finrank K U) + (tension U ms : ℝ) + b

theorem base_succ (D j : ℕ) : base D (j+1) = base D j + j - D := by
  unfold base; push_cast; ring

end
end StarCount
