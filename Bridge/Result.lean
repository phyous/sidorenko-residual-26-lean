/- January 1, 2027. Apache-2.0. See LICENSE and NOTICE. -/
import Bridge.Summation

namespace SidorenkoSpansBridge

open Module Submodule
open scoped BigOperators
open OAI.SidorenkoCounterexample

theorem sum_triangular (h : Fin 33 → ℕ) (hh : ∀ e, h e = 0 ∨ h e = 2)
    (hsupp : ∀ e, separationCount e = 1 ∨ h e = 0) :
    (∑ i : Fin 33, triangular (h i)) = 3 * ((activePairs h).length : ℝ) := by
  classical
  have hset : (Finset.univ.filter fun i : Fin 33 => h i = 2) =
      (activePairs h).toFinset.image pairIndex := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image,List.mem_toFinset]
    constructor
    · intro hi
      obtain ⟨e,he,he'⟩ := allowed_covers_sep_one i ((hsupp i).resolve_right (by omega))
      exact ⟨e, List.mem_filter.mpr ⟨he, by simp [he',hi]⟩, he'⟩
    · rintro ⟨e,he,rfl⟩
      exact activePairs_h_eq_two he
  have hinj : Set.InjOn pairIndex (activePairs h).toFinset := by
    intro e he f hf
    exact pairIndex_injective_on_allowed e (activePairs_mem_allowed (List.mem_toFinset.mp he))
      f (activePairs_mem_allowed (List.mem_toFinset.mp hf))
  calc
    _ = ∑ i : Fin 33, if h i = 2 then (3 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      rcases hh i with hi|hi <;> norm_num [triangular,hi]
    _ = _ := by
      rw [← Finset.sum_filter, hset, Finset.sum_const, nsmul_eq_mul,
        Finset.card_image_of_injOn hinj, List.toFinset_card_of_nodup (activePairs_nodup h),mul_comm]

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
variable [Fintype K] [Finite E] (ω : LinearMap.BilinForm K E)

/-- The sparse and dense branches, with the same universal prefactor. -/
theorem nondirectPairProfile_card_bound_5_with_gain
    (h2 : (2 : K) ≠ 0) (ha : ω.IsAlt) (hω : ω.Nondegenerate)
    (D : ℕ) (hD : 2 * D = finrank K E)
    (h : Fin 33 → ℕ) (hh : ∀ e, h e = 0 ∨ h e = 2)
    (hsupp : ∀ e, separationCount e = 1 ∨ h e = 0) (hd : 5 ≤ D) :
    (Nat.card (NonDirectPairProfile ω h) : ℝ) ≤
      bridgeFactor * (lagrangianConstant D) ^ 13 *
        (Nat.card (SymplecticLagrangian ω) : ℝ) ^ 13 *
        (Fintype.card K : ℝ) ^ (-(D : ℝ) + (5 - 2 * ((activePairs h).length : ℝ))) := by
  by_cases hmd : (activePairs h).length + 6 ≤ D
  · exact nondirectPairProfile_card_bound_sparse_5 ω h2 ha hω D hD h hh hsupp hmd
  have hc : (Nat.card (NonDirectPairProfile ω h) : ℝ) ≤ (Nat.card (PairDimProfile ω h) : ℝ) := by
    exact_mod_cast Nat.card_le_card_of_injective
      (fun L : NonDirectPairProfile ω h => L.val) (fun a b he => Subtype.ext he)
  have he : (-(StarCount.bill D (activePairs h).length : ℝ)) =
      -(D : ℝ) + (5 - 2 * ((activePairs h).length : ℝ)) := by
    rw [StarCount.bill,min_eq_right (by omega),Nat.cast_add,Nat.cast_mul,Nat.cast_sub hd]
    push_cast
    ring
  have h1 := StarCount.pair_bound h2 ha hω hD hd h hh
  rw [he] at h1
  exact hc.trans h1

/-- Weighted count including the center gain on the supported profiles. -/
theorem weighted_bound_5
    (h2 : (2 : K) ≠ 0) (ha : ω.IsAlt) (hω : ω.Nondegenerate)
    (D : ℕ) (hD : 2 * D = finrank K E)
    (h : Fin 33 → ℕ) (hh : ∀ e, h e = 0 ∨ h e = 2)
    (hsupp : ∀ e, separationCount e = 1 ∨ h e = 0) (hD5 : 5 ≤ D) :
    (Nat.card (NonDirectPairProfile ω h) : ℝ) *
      (Fintype.card K : ℝ) ^ ((2 / 3 : ℝ) * ∑ e : Fin 33, triangular (h e)) ≤
      bridgeFactor * (lagrangianConstant D) ^ 13 *
        (Nat.card (SymplecticLagrangian ω) : ℝ) ^ 13 *
        (Fintype.card K : ℝ) ^ (-(D : ℝ) + 5) := by
  have hq : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  have hl := nondirectPairProfile_card_bound_5_with_gain ω h2 ha hω D hD h hh hsupp hD5
  refine (mul_le_mul_of_nonneg_right hl (Real.rpow_nonneg hq.le _)).trans_eq ?_
  rw [mul_assoc, ← Real.rpow_add hq, sum_triangular h hh hsupp]
  congr 2
  ring

/-- The unweighted count for the supported profiles at every dimension. -/
theorem nondirectPairProfile_card_bound_5
    (h2 : (2 : K) ≠ 0) (ha : ω.IsAlt) (hω : ω.Nondegenerate)
    (D : ℕ) (hD : 2 * D = finrank K E)
    (h : Fin 33 → ℕ) (hh : ∀ e, h e = 0 ∨ h e = 2)
    (hsupp : ∀ e, separationCount e = 1 ∨ h e = 0) :
    (Nat.card (NonDirectPairProfile ω h) : ℝ) ≤
      bridgeFactor * (lagrangianConstant D) ^ 13 *
        (Nat.card (SymplecticLagrangian ω) : ℝ) ^ 13 *
        (Fintype.card K : ℝ) ^ (-(D : ℝ) + 5) := by
  by_cases hd : 5 ≤ D
  · have hq : (1 : ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
    apply (nondirectPairProfile_card_bound_5_with_gain ω h2 ha hω D hD h hh hsupp hd).trans
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hq (by linarith [Nat.cast_nonneg (α := ℝ) (activePairs h).length]))
      (mul_nonneg (mul_nonneg (one_le_bridgeFactor.trans' (by norm_num))
        (pow_nonneg (lagrangianConstant_pos D).le _)) (pow_nonneg (Nat.cast_nonneg _) _))
  · simpa using nondirectPairProfile_card_bound_of_le ω D h 5 (by omega)

/-- Residual count in the zero-excess case with all constants expanded.
Only original OAI definitions occur in the statement. -/
theorem weighted_zero_excess
    (h2 : (2 : K) ≠ 0) (ha : ω.IsAlt) (hω : ω.Nondegenerate)
    (D : ℕ) (hD : 2 * D = finrank K E)
    (h : Fin 33 → ℕ) (hh : ∀ e, h e = 0 ∨ h e = 2)
    (hz : separationExcess h = 0) (hd : 5 ≤ D) :
    (Nat.card (NonDirectPairProfile ω h) : ℝ) *
      (Fintype.card K : ℝ) ^ ((2 / 3 : ℝ) * ∑ e : Fin 33, triangular (h e)) ≤
      (2 ^ 28 * 65 ^ 56 : ℝ) * (((D : ℝ) + 1) * 2^D) ^ 13 *
        (Nat.card (SymplecticLagrangian ω) : ℝ) ^ 13 *
        (Fintype.card K : ℝ) ^ (-(D : ℝ) + 5) :=
  weighted_bound_5 ω h2 ha hω D hD h hh (support_of_separationExcess_zero h hz) hd

end SidorenkoSpansBridge
