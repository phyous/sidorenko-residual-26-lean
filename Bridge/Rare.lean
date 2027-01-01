/- January 1, 2027. Apache-2.0. See LICENSE and NOTICE. -/
import Bridge.Star

namespace StarCount
open Module Submodule OAI.SidorenkoCounterexample
open scoped BigOperators
noncomputable section
open Classical

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
variable {ω : LinearMap.BilinForm K E}
variable [Fintype K]
local notation "q" => (Fintype.card K : ℝ)

/- Extend the one-line witness incidence in OpenAI's
lagrangian_bad_intersection_card to arbitrary-dimensional witnesses. -/
theorem sub_witness (P M : Lag ω) {j : ℕ} (hj : j ≤ ov P.val M) :
    ∃ S : DimSubspace K M.val j, S.val.map M.val.subtype ≤ P.val := by
  let A := P.val.comap M.val.subtype
  have ha : finrank K ↥A = ov P.val M := by
    rw [(Submodule.equivMapOfInjective M.val.subtype M.val.subtype_injective A).finrank_eq]
    unfold A ov
    rw [Submodule.map_comap_subtype, inf_comm]
  obtain ⟨f,hf⟩ := exists_linearIndependent_of_le_finrank (R:=K) (M:=A) (n:=j)
    (by rw [ha]; exact hj)
  let T := Submodule.span K (Set.range f)
  have ht : finrank K ↥T = j := by simpa [T] using finrank_span_eq_card hf
  refine ⟨⟨T.map A.subtype,?_⟩,?_⟩
  · exact (Submodule.equivMapOfInjective A.subtype A.subtype_injective T).finrank_eq.symm.trans ht
  · rintro x ⟨y, hy,rfl⟩
    exact (Submodule.map_subtype_le A T) hy

theorem heavy [Finite E] [Fintype (Lag ω)] {D j : ℕ}
    (h2 : (2 : K) ≠ 0) (ha : ω.IsAlt) (hn : ω.Nondegenerate) (hD : 2*D=finrank K E)
    (M : Lag ω) (hj : j ≤ D) :
    (∑ P : Lag ω, ind (j ≤ ov P.val M)) ≤
      2^j * lagrangianConstant D * (Nat.card (Lag ω) : ℝ) *
        q ^ (-(j : ℝ)*((j : ℝ)+1)/2) := by
  let G := DimSubspace K M.val j
  let X := {P : Lag ω // j ≤ ov P.val M}
  let Inc := Σ S : G, {P : Lag ω // S.val.map M.val.subtype ≤ P.val}
  let f : X → Inc := fun P =>
    ⟨(sub_witness P.val M P.property).choose,
      ⟨P.val,(sub_witness P.val M P.property).choose_spec⟩⟩
  have hi : Function.Injective f := by
    intro P Q h
    exact Subtype.ext (congrArg (fun i : Inc => i.2.val) h)
  have hs (S : G) : (Nat.card {P : Lag ω // S.val.map M.val.subtype ≤ P.val} : ℝ) ≤
      lagrangianConstant D * (Nat.card (Lag ω) : ℝ) * q ^ base D j := by
    have hdim : finrank K ↥(S.val.map M.val.subtype) = j :=
      (Submodule.equivMapOfInjective M.val.subtype M.val.subtype_injective S.val).finrank_eq.symm.trans S.property
    simpa only [hdim,base] using
      containingLagrangian_card_rpow ω h2 ha hn D hD (S.val.map M.val.subtype)
  have hr := lag_rank hn hD M
  have hg : (Nat.card G : ℝ) ≤ 2^j * q ^ (j*(D-j)) := by
    simpa only [hr] using subspace_count_upper (K:=K) (V:=M.val) j (by omega)
  rw [sum_ind]
  calc
    (Nat.card X : ℝ) ≤ (Nat.card Inc : ℝ) := by
      exact_mod_cast Nat.card_le_card_of_injective f hi
    _ ≤ _ := (real_card_sigma_le _ hs).trans (mul_le_mul_of_nonneg_right hg
      (mul_nonneg (mul_nonneg (lagrangianConstant_pos D).le (Nat.cast_nonneg _))
        (Real.rpow_nonneg (q_pos K).le _)))
    _ = _ := by
      have he : ((j*(D-j) : ℕ):ℝ)+base D j = -(j:ℝ)*((j:ℝ)+1)/2 := by
        rw [Nat.cast_mul,Nat.cast_sub hj,base]
        ring
      rw [← he,Real.rpow_add (q_pos K),Real.rpow_natCast]
      ring

def fine (D : ℕ) := if D ≤ 9 then 15 else 21

theorem rare_bound [Finite E] [Fintype (Lag ω)] {D : ℕ}
    (h2 : (2 : K) ≠ 0) (ha : ω.IsAlt) (hn : ω.Nondegenerate)
    (hD : 2*D=finrank K E) (hd : 5 ≤ D) (M : Lag ω) :
    (∑ P : Lag ω, ind (cap D < ov P.val M)) ≤
      factor D * (Nat.card (Lag ω) : ℝ) * q ^ (-(fine D : ℝ)) := by
  have hj : cap D + 1 ≤ D := by unfold cap; split_ifs <;> omega
  have ht := heavy h2 ha hn hD M hj
  have hk : 2^(cap D + 1) * lagrangianConstant D ≤ factor D := by
    unfold factor
    apply mul_le_mul_of_nonneg_right _ (lagrangianConstant_pos D).le
    unfold cap; split_ifs <;> norm_num
  have he : (-((cap D + 1 : ℕ):ℝ)*(((cap D + 1 : ℕ):ℝ)+1)/2) = -(fine D : ℝ) := by
    unfold cap fine; split_ifs <;> norm_num
  rw [he] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg _))
    (Real.rpow_nonneg (q_pos K).le _))

end
end StarCount
