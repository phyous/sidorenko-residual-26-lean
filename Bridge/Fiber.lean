/- January 1, 2027. Apache-2.0. See LICENSE and NOTICE. -/
import Bridge.Event

namespace StarCount
open Module Submodule OAI.SidorenkoCounterexample
open scoped BigOperators
noncomputable section
open Classical

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
variable {ω : LinearMap.BilinForm K E}
open Sidorenko Function
variable [Fintype K] [Fintype E] [Fintype (Lag ω)]
local notation "q" => (Fintype.card K : ℝ)
local notation "N" => (Nat.card (Lag ω) : ℝ)

theorem fiber_sum {A : Type*} [Fintype A] (x : Point) (f : (Point → A) → ℝ) :
    (∑ a : Point → A, ∑ z : A, f (update a x z)) =
      (Nat.card A : ℝ) * ∑ a : Point → A, f a := by
  let swap : ((Point → A) × A) → ((Point → A) × A) :=
    fun z => (update z.1 x z.2,z.1 x)
  have hi : Involutive swap := by
    rintro ⟨a,z⟩
    simp [swap]
  have h := Equiv.sum_comp hi.toPerm (fun z : ((Point → A) × A) => f z.1)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  change (∑ a : Point → A, ∑ z : A, f (update a x z)) =
      ∑ a : Point → A, ∑ _z : A, f a at h
  rw [h]
  simp [Nat.card_eq_fintype_card,Finset.mul_sum]

theorem factor_pos (D : ℕ) : 0 < factor D :=
  mul_pos (by norm_num) (lagrangianConstant_pos D)

theorem leaf_fiber {D : ℕ} (h2 : (2 : K) ≠ 0) (ha : ω.IsAlt) (hn : ω.Nondegenerate)
    (hD : 2*D=finrank K E) (hd : 5 ≤ D)
    {G : Finset Pair} (hG : ∀ z ∈ G, z ∈ allowed)
    {S : Finset Point} {v : Point} (hv : v ∈ S) (hleaf : (atSite G S v).card = 1)
    (f : Point → Lag ω) :
    (∑ P : Lag ω, ind (good G S (update f v P))) ≤
      ind (good G (S.erase v) f) * (factor D * N * q ^ (-((3 : ℕ) : ℝ))) := by
  obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < (atSite G S v).card by omega)
  obtain ⟨_,hw,hedge,hg,_⟩ := at_info hG he
  obtain ⟨hne,hw⟩ := Finset.mem_erase.mp hw
  let w := other v e
  change w ≠ v at hne
  have hwe : edge v w ∈ G := hedge.symm ▸ hg
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (star_bound h2 ha hn hD hd [f w] (by trivial))
    (ind_nonneg (good G (S.erase v) f)))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro T _
  by_cases ht : good G S (update f v T)
  · have hr := good_erase ht
    have htw : ov T.val (f w) = 2 := by
      simpa only [update_self,update_of_ne hne] using (ht v hv w hw (hG _ hwe)).2 hwe
    simp [ind,ht,hr,star,htw]
  · rw [ind,ite_eq_right ht]
    exact mul_nonneg (ind_nonneg _) (ind_nonneg _)

theorem low_fiber {D : ℕ} (h2 : (2 : K) ≠ 0) (ha : ω.IsAlt) (hn : ω.Nondegenerate)
    (hD : 2*D=finrank K E) (hd : 5 ≤ D)
    {G : Finset Pair} (hG : ∀ z ∈ G, z ∈ allowed)
    {S : Finset Point} {v : Point} (hv : v ∈ S) (f : Point → Lag ω) :
    (∑ P : Lag ω, ind (branch D G S none (update f v P))) ≤
      ind (good G (S.erase v) f) *
        (factor D * N * q ^ (-(saving D (ports G S v).length : ℝ))) := by
  by_cases hex : ∃ P, branch D G S none (update f v P)
  · obtain ⟨P,hP⟩ := hex
    have hg := good_erase hP.1
    have hl : low D (S.erase v) f := low_erase hP.2
    have hr := ready_list hg hl (ports G S v) (ports_tight G S v)
      (fun w hw => (on_ports hw).1)
    have hle := star_bound h2 ha hn hD hd _ hr
    rw [List.length_map] at hle
    rw [show ind (good G (S.erase v) f) = 1 by simp [ind,hg],one_mul]
    apply le_trans _ hle
    apply Finset.sum_le_sum
    intro T _
    by_cases ht : branch D G S none (update f v T)
    · have hh := good_star hG hv ht.1
      simp [ind,ht,hh]
    · simpa only [ind, ite_eq_right ht] using ind_nonneg (star T ((ports G S v).map f))
  · push Not at hex
    have hf := factor_pos D
    have hc := ind_nonneg (good G (S.erase v) f)
    simp only [show ∀ P, ind (branch D G S none (update f v P)) = 0 by
      intro P; simp [ind,hex P], Finset.sum_const_zero]
    positivity

theorem high_fiber {D : ℕ} (h2 : (2 : K) ≠ 0) (ha : ω.IsAlt) (hn : ω.Nondegenerate)
    (hD : 2*D=finrank K E) (hd : 5 ≤ D)
    (G : Finset Pair) (S : Finset Point) (v w : Point) (f : Point → Lag ω) :
    (∑ P : Lag ω, ind (branch D G S (some (v,w)) (update f v P))) ≤
      ind (good G (S.erase v) f) * (factor D * N * q ^ (-(fine D : ℝ))) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (rare_bound h2 ha hn hD hd (f w))
    (ind_nonneg (good G (S.erase v) f)))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro T _
  by_cases ht : branch D G S (some (v,w)) (update f v T)
  · have hg := good_erase ht.1
    obtain ⟨_,_,hne,hg'⟩ := ht.2
    rw [update_self,update_of_ne hne.symm] at hg'
    simp [ind,ht,hg,hg']
  · rw [ind,ite_eq_right ht]
    exact mul_nonneg (ind_nonneg _) (ind_nonneg _)

end
end StarCount
