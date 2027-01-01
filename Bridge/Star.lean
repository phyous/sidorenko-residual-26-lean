/- January 1, 2027. Apache-2.0. See LICENSE and NOTICE. -/
import Bridge.Pairs

namespace StarCount
open Module Submodule OAI.SidorenkoCounterexample
open scoped BigOperators
noncomputable section
open Classical

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
variable {ω : LinearMap.BilinForm K E}
variable [Fintype K]
local notation "q" => (Fintype.card K : ℝ)

def star (P : Lag ω) (ls : List (Lag ω)) : Prop := ∀ M ∈ ls, ov P.val M = 2

theorem slots_nonneg (P : Lag ω) (ls : List (Lag ω)) : 0 ≤ slots P ls := by
  induction ls with
  | nil => simp [slots]
  | cons M ls ih =>
    simp only [slots,List.map_cons,List.prod_cons] at *
    exact mul_nonneg (Nat.cast_nonneg _) ih

theorem slots_eq [Finite E] (P : Lag ω) (ls : List (Lag ω)) (h : star P ls) :
    slots P (twice ls) = q ^ (4 * (ls.length : ℝ)) := by
  induction ls with
  | nil => simp [slots,twice]
  | cons M ls ih =>
    have hm : finrank K ↥(P.val ⊓ M.val : Submodule K E) = 2 := h M (List.mem_cons_self ..)
    specialize ih (fun N hN => h N (List.mem_cons_of_mem _ hN))
    change slots P (M::M::twice ls) = _
    simp only [slots,List.map_cons,List.prod_cons] at *
    rw [ih,card_pow,hm,List.length_cons,Nat.cast_add,Nat.cast_one,
      ← Real.rpow_add (q_pos K), ← Real.rpow_add (q_pos K)]
    congr 1
    push_cast
    ring

theorem price_bot (D b : ℕ) (ls : List (Lag ω)) :
    price D ⊥ ls b = (b : ℝ) := by
  suffices tension (⊥ : Submodule K E) ls = 0 by simp [price,this,base]
  unfold tension
  induction ls with
  | nil => simp
  | cons M ls ih => simp [ov]; exact ih

def factor (D : ℕ) : ℝ := 6^6*lagrangianConstant D
def saving (D d : ℕ) : ℕ := 4*d - allowance D d

theorem star_bound [Fintype E] [Fintype (Lag ω)]
    {D : ℕ} (h2 : (2 : K) ≠ 0) (ha : ω.IsAlt) (hn : ω.Nondegenerate)
    (hD : 2*D=finrank K E) (hd : 8 ≤ D)
    (ls : List (Lag ω)) (hr : ready D ls) :
    (∑ P : Lag ω, ind (star P ls)) ≤
      factor D * (Nat.card (Lag ω) : ℝ) * q ^ (-(saving D ls.length : ℝ)) := by
  obtain ⟨b,hb,hp,hsize⟩ := ready_plan hd hr
  have h0 := plan_bound h2 ha hn hD hp
  rw [price_bot] at h0
  let W := q ^ (4 * (ls.length : ℝ))
  have hw : 0 < W := Real.rpow_pos_of_pos (q_pos K) _
  apply le_of_mul_le_mul_right _ hw
  calc
    _ ≤ mass (⊥ : Submodule K E) (twice ls) := by
      rw [Finset.sum_mul,mass]
      apply Finset.sum_le_sum
      intro P _
      by_cases hpa : star P ls
      · simp [ind,hpa, slots_eq P ls hpa,W]
      · simpa [ind,hpa] using slots_nonneg P (twice ls)
    _ ≤ (6 : ℝ)^(twice ls).length * (lagrangianConstant D * (Nat.card (Lag ω) : ℝ)) *
        q ^ (b : ℝ) := h0
    _ ≤ _ := by
      unfold factor W
      rw [mul_assoc _ (q ^ _),← Real.rpow_add (q_pos K)]
      apply mul_le_mul
      · rw [mul_assoc ((6 : ℝ)^6) (lagrangianConstant D)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hsize)
          (mul_nonneg (lagrangianConstant_pos D).le (Nat.cast_nonneg _))
      · apply Real.rpow_le_rpow_of_exponent_le (q_one K)
        have hc : b + saving D ls.length ≤ 4*ls.length := by
          unfold saving
          have he : allowance D ls.length ≤ 4*ls.length := by unfold allowance; split <;> omega
          omega
        have ht := (Nat.cast_le (α := ℝ)).mpr hc
        push_cast at ht
        linarith
      · exact Real.rpow_nonneg (q_pos K).le _
      · have hnn := (lagrangianConstant_pos D).le
        positivity

end
end StarCount
