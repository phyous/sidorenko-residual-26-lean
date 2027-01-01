/- January 1, 2027. Apache-2.0. See LICENSE and NOTICE. -/
import Bridge.Envelope

namespace StarCount
open Module Submodule OAI.SidorenkoCounterexample
open scoped BigOperators
noncomputable section
open Classical

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
variable {ω : LinearMap.BilinForm K E}
variable [Fintype K]
local notation "q" => (Fintype.card K : ℝ)

/-- At a slot only the suffix B needs to be desensitized to overlaps.
A is the part relying on the crude unit charge. -/
theorem local_ranks {D b j : ℕ} (hn : ω.Nondegenerate) (hD : 2*D=finrank K E)
    (U : Submodule K E) (L : Lag ω) (A B : List (Lag ω))
    (hs : ∀ M ∈ B, ov L.val M + 2 * finrank K U + B.length ≤ D + ov U L + j)
    (x : E) (hx : x ∈ entry U L) :
    ∃ T ∈ (U ⊓ L.val) :: entry U L :: B.map (hit U L),
       x ∈ T ∧ price D (join U x) (A++B) b ≤
          price D U (L::(A++B)) (b+A.length+j) - (finrank K T : ℝ) := by
  have hxL : x ∈ L.val := by rw [entry_eq] at hx; exact hx.2
  by_cases hu : x ∈ U
  · refine ⟨U ⊓ L.val, List.mem_cons_self .., ⟨hu,hxL⟩,?_⟩
    have ht : join U x = U := sup_eq_right.mpr ((span_singleton_le_iff_mem ..).mpr hu)
    rw [ht,price,price,tension_cons]
    change _ ≤ _ - (ov U L : ℝ)
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) A.length, Nat.cast_nonneg (α := ℝ) j]
  have hd : finrank K (join U x) = finrank K U + 1 := by
    rw [join_dim,ite_eq_right hu]
  have hra := tension_le (ω := ω) U x A
  by_cases hm : ∃ M ∈ B, x ∈ U ⊔ M.val
  · obtain ⟨M,hM,hxM⟩ := hm
    refine ⟨hit U L M, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨M,hM,rfl⟩)),⟨hxL,hxM⟩,?_⟩
    have hrl := hit_rank U L M
    have hrb := tension_le (ω := ω) U x B
    have hc : finrank K U + tension (join U x) A + tension (join U x) B +
        finrank K ↥(hit U L M) ≤
        D + ov U L + tension U A + tension U B + A.length + j := by
      specialize hs M hM
      omega
    have hr := (Nat.cast_le (α := ℝ)).mpr hc
    rw [price,price,hd,base_succ,tension_cons,tension_append,tension_append]
    push_cast at hr ⊢
    linarith
  · refine ⟨entry U L, List.mem_cons_of_mem _ (List.mem_cons_self ..), hx,?_⟩
    have hrl := entry_rank hn hD U L
    have hrb := tension_eq U x B (by simpa using hm)
    have hc : finrank K U + tension (join U x) A + tension (join U x) B +
        finrank K ↥(entry U L) ≤
        D + ov U L + tension U A + tension U B + A.length + j := by omega
    have hr := (Nat.cast_le (α := ℝ)).mpr hc
    rw [price,price,hd,base_succ,tension_cons,tension_append,tension_append]
    push_cast at hr ⊢
    linarith

theorem local_sum [Fintype E] {D b j : ℕ} (hn : ω.Nondegenerate) (hD : 2*D=finrank K E)
    (U : Submodule K E) (L : Lag ω) (A B : List (Lag ω))
    (hB : B.length ≤ 4)
    (hs : ∀ M ∈ B, ov L.val M + 2 * finrank K U + B.length ≤ D + ov U L + j) :
    (∑ x : E, ind (x ∈ entry U L) * q ^ price D (join U x) (A++B) b) ≤
        6 * q ^ price D U (L::(A++B)) (b+A.length+j) := by
  apply le_trans (b := ((((U ⊓ L.val) :: entry U L :: B.map (hit U L)).length : ℕ) : ℝ) *
    q ^ price D U (L::(A++B)) (b+A.length+j))
  · apply cover_subspaces
    intro x
    by_cases hx : x ∈ entry U L
    · right
      obtain ⟨T,hT,hxT,hsT⟩ := local_ranks (b := b) hn hD U L A B hs x hx
      refine ⟨T,hT,hxT,?_⟩
      simp only [ind,hx,↓reduceIte,one_mul]
      exact Real.rpow_le_rpow_of_exponent_le (q_one K) hsT
    · left; simp [ind,hx]
  · apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (q_pos K).le _)
    rw [List.length_cons,List.length_cons,List.length_map]
    exact_mod_cast (show B.length + 1 + 1 ≤ 6 by omega)

end
end StarCount
