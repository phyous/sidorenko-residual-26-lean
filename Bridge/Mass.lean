/- January 1, 2027. Apache-2.0. See LICENSE and NOTICE. -/
import Bridge.Control

namespace StarCount
open Module Submodule OAI.SidorenkoCounterexample
open scoped BigOperators
noncomputable section
open Classical

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
variable {ω : LinearMap.BilinForm K E}
variable [Fintype K]
local notation "q" => (Fintype.card K : ℝ)

def slots (P : Lag ω) (ms : List (Lag ω)) : ℝ :=
    (ms.map fun M => (Nat.card ↥(P.val ⊓ M.val : Submodule K E) : ℝ)).prod

def mass [Fintype (Lag ω)] (U : Submodule K E) (ms : List (Lag ω)) : ℝ :=
    ∑ P : Lag ω, ind (U ≤ P.val) * slots P ms

theorem slot_sum [Fintype E] (P M : Lag ω) :
    (Nat.card ↥(P.val ⊓ M.val : Submodule K E) : ℝ) =
      ∑ x : E, ind (x ∈ (P.val ⊓ M.val : Submodule K E)) := by
  exact (sum_ind (fun x : E => x ∈ (P.val ⊓ M.val : Submodule K E))).symm

theorem slot_restrict (P M : Lag ω) (U : Submodule K E) (x : E) :
    ind (U ≤ P.val) * ind (x ∈ (P.val ⊓ M.val : Submodule K E)) =
    ind (x ∈ entry U M) * ind (join U x ≤ P.val) := by
  have he : x ∈ (P.val ⊓ M.val : Submodule K E) ↔ x ∈ P.val ∧ x ∈ M.val :=
    Submodule.mem_inf
  have ha : join U x ≤ P.val ↔ x ∈ P.val ∧ U ≤ P.val := by
    rw [join, sup_le_iff,span_singleton_le_iff_mem]
  have hb : x ∈ entry U M ↔ x ∈ ω.orthogonal U ∧ x ∈ M.val := by
    rw [entry_eq]; exact Submodule.mem_inf
  by_cases hu : U ≤ P.val
  · by_cases hx : x ∈ P.val
    · have ho : x ∈ ω.orthogonal U := by
        have hp : x ∈ ω.orthogonal P.val := by rw [P.property]; exact hx
        exact fun y hy => hp y (hu hy)
      simp [ind,he,ha,hb,hx,ho,hu]
    · simp [ind,he,ha,hb,hx]
  · simp [ind,hu,ha]

theorem mass_cons [Fintype E] [Fintype (Lag ω)]
    (U : Submodule K E) (M : Lag ω) (ms : List (Lag ω)) :
    mass U (M::ms) =
      ∑ x : E, ind (x ∈ entry U M) * mass (join U x) ms := by
  unfold mass
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset E))]
  apply Finset.sum_congr rfl
  intro P _
  have he : slots P (M::ms) =
      (Nat.card ↥(P.val ⊓ M.val : Submodule K E) : ℝ) * slots P ms := by simp [slots]
  rw [he,slot_sum,←mul_assoc,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [slot_restrict,mul_assoc]

inductive Plan (D : ℕ) : Submodule K E → List (Lag ω) → ℕ → Prop
  | stop (U : Submodule K E) : Plan D U [] 0
  | step {U : Submodule K E} (L : Lag ω) (A B : List (Lag ω)) {b : ℕ} (j : ℕ)
      (hB : B.length ≤ 4)
      (hs : ∀ M ∈ B, ov L.val M + 2 * finrank K U + B.length ≤ D + ov U L + j)
      (hi : ∀ x ∈ L.val, Plan D (join U x) (A++B) b) :
      Plan D U (L :: (A++B)) (b+A.length+j)

theorem plan_bound [Fintype E] [Fintype (Lag ω)]
    {D b : ℕ} (h2 : (2 : K) ≠ 0) (ha : ω.IsAlt) (hn : ω.Nondegenerate)
    (hD : 2*D=finrank K E)
    {U : Submodule K E} {ms : List (Lag ω)} (hp : Plan D U ms b) :
    mass U ms ≤
      (6:ℝ)^ms.length * (lagrangianConstant D * (Nat.card (Lag ω) : ℝ)) *
        q ^ price D U ms b := by
  induction hp with
  | stop U =>
    have ht := containingLagrangian_card_rpow ω h2 ha hn D hD U
    unfold mass
    simp only [slots,List.map_nil,List.prod_nil,mul_one, List.length_nil,pow_zero,one_mul,
      sum_ind (fun P : Lag ω => U ≤ P.val)]
    simpa [price,tension,base] using ht
  | @step U L A B b j hB hs hi ih =>
    let a : ℝ := 6 ^ (A++B).length * (lagrangianConstant D * (Nat.card (Lag ω) : ℝ))
    have ha0 : 0 ≤ a :=
      mul_nonneg (by positivity) (mul_nonneg (lagrangianConstant_pos D).le (by positivity))
    rw [mass_cons]
    calc
      _ ≤ ∑ x : E, a * (ind (x ∈ entry U L) * q ^ price D (join U x) (A++B) b) := by
        apply Finset.sum_le_sum
        intro x _
        by_cases hx : x ∈ entry U L
        · have hx' : x ∈ L.val := by rw [entry_eq] at hx; exact hx.2
          simpa only [ind,hx,↓reduceIte,one_mul] using ih x hx'
        · simp [ind,hx]
      _ ≤ a * (6 * q ^ price D U (L::(A++B)) (b+A.length+j)) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (local_sum hn hD U L A B hB hs) ha0
      _ = _ := by
        rw [List.length_cons,pow_succ]
        unfold a
        ring

end
end StarCount
