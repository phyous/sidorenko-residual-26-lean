/- January 1, 2027. Apache-2.0. See LICENSE and NOTICE. -/
import Bridge.GraphBound
import Bridge.SpansBridge

namespace StarCount
open Module Submodule OAI.SidorenkoCounterexample
open scoped BigOperators
noncomputable section
open Classical

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
variable {ω : LinearMap.BilinForm K E}
open Sidorenko SidorenkoSpansBridge

theorem exact_good (h : Fin 33 → ℕ) (hh : ∀ e, h e = 0 ∨ h e = 2) (L : PairDimProfile ω h) :
    good (activePairs h).toFinset Finset.univ L.val := by
  intro v _ w _ hA
  have hp : pairSpaces ω L.val (pairIndex (edge v w)) = (L.val v).val ⊓ (L.val w).val := by
    rw [pairSpaces,pairIndex_spec _ hA]
    rcases le_total v w with hv|hv
    · simp [pairToFinset,edge,min_eq_left hv,max_eq_right hv]
    · simp [pairToFinset,edge,min_eq_right hv,max_eq_left hv,inf_comm]
  have hi : ov (L.val v).val (L.val w) = h (pairIndex (edge v w)) := by
    rw [ov,← hp]; exact L.property _
  rw [hi]
  constructor
  · rcases hh (pairIndex (edge v w)) with he|he <;> omega
  · intro he
    exact activePairs_h_eq_two (List.mem_toFinset.mp he)

variable [Fintype K] [Finite E]
local notation "q" => (Fintype.card K : ℝ)
local notation "N" => (Nat.card (Lag ω) : ℝ)

/-- Actual pair-profile cardinality, including profiles with independent spaces. -/
theorem pair_bound {D : ℕ} (h2 : (2 : K) ≠ 0) (ha : ω.IsAlt) (hn : ω.Nondegenerate)
    (hD : 2*D = finrank K E) (hd : 5 ≤ D)
    (h : Fin 33 → ℕ) (hh : ∀ e, h e = 0 ∨ h e = 2) :
    (Nat.card (PairDimProfile ω h) : ℝ) ≤
      bridgeFactor * (lagrangianConstant D)^13 * N^13 *
        q ^ (-(StarCount.bill D (activePairs h).length : ℝ)) := by
  letI : Fintype E := Fintype.ofFinite _
  letI : Fintype (Lag ω) := Fintype.ofFinite _
  let G := (activePairs h).toFinset
  have hG : ∀ z ∈ G, z ∈ allowed :=
    fun _ hz => activePairs_mem_allowed (List.mem_toFinset.mp hz)
  let Good := {f : Point → Lag ω // good G Finset.univ f}
  have hc : (Nat.card (PairDimProfile ω h) : ℝ) ≤ (Nat.card Good : ℝ) := by
    let g : PairDimProfile ω h → Good := fun L => ⟨L.val, exact_good h hh L⟩
    have hg : Function.Injective g := fun _ _ he => Subtype.ext (congrArg (fun z : Good => z.val) he)
    exact_mod_cast Nat.card_le_card_of_injective g hg
  have hk := graph_bound h2 ha hn hD hd hG Finset.univ
  rw [sum_ind] at hk
  refine (hc.trans hk).trans ?_
  have hcard : (live G Finset.univ).card = (activePairs h).length := by
    simpa [live,G] using List.toFinset_card_of_nodup (activePairs_nodup h)
  rw [graphPrice,hcard,Finset.card_univ,show Fintype.card Point = 13 by rfl]
  have hc' : ((170 : ℝ) * 6^6)^13 ≤ bridgeFactor := by norm_num [bridgeFactor]
  rw [factor,← mul_assoc (170 : ℝ) _,mul_pow]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc' (pow_nonneg (lagrangianConstant_pos D).le _))
      (pow_nonneg (Nat.cast_nonneg _) _)) (Real.rpow_nonneg (q_pos K).le _)

end
end StarCount
