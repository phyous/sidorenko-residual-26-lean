/- January 1, 2027. Apache-2.0. See LICENSE and NOTICE. -/
import OAI.Combinatorics.Sidorenko.Spans
import Sidorenko.Rank

namespace StarCount
open Module Submodule OAI.SidorenkoCounterexample
open scoped BigOperators
noncomputable section
open Classical

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
variable {ω : LinearMap.BilinForm K E}

abbrev Lag (ω : LinearMap.BilinForm K E) := SymplecticLagrangian ω

def join (U : Submodule K E) (x : E) := (K ∙ x) ⊔ U
def ov (U : Submodule K E) (L : Lag ω) := finrank K ↥(U ⊓ L.val : Submodule K E)

def entry (U : Submodule K E) (L : Lag ω) := ω.orthogonal (U ⊔ L.val)

def hit (U : Submodule K E) (L M : Lag ω) := L.val ⊓ (U ⊔ M.val)

theorem lag_rank {D : ℕ} (hn : ω.Nondegenerate) (hD : 2*D=finrank K E)
    (L : Lag ω) : finrank K ↥L.val = D := by
  have h := self_orthogonal_twice_finrank ω L.val hn L.property
  omega

theorem entry_rank {D : ℕ} (hn : ω.Nondegenerate) (hD : 2*D=finrank K E)
    (U : Submodule K E) (L : Lag ω) :
    finrank K ↥(entry U L) + finrank K U = D + ov U L := by
  have h := finrank_sup_add_finrank_inf_eq U L.val
  have ht := lag_rank hn hD L
  have hle := Submodule.finrank_le (U ⊔ L.val : Submodule K E)
  unfold ov entry
  rw [ω.finrank_orthogonal hn]
  omega

theorem entry_eq (U : Submodule K E) (L : Lag ω) :
    entry U L = ω.orthogonal U ⊓ L.val := by
  rw [entry, orthogonal_sup_eq, L.property]

theorem hit_rank (U : Submodule K E) (L M : Lag ω) :
    finrank K ↥(hit U L M) ≤ finrank K U + ov L.val M := by
  have h := finrank_sup_add_finrank_inf_eq L.val (U ⊔ M.val)
  have a := finrank_sup_add_finrank_inf_eq L.val M.val
  have b := finrank_sup_add_finrank_inf_eq U M.val
  have ht : (L.val ⊔ M.val : Submodule K E) ≤ L.val ⊔ (U ⊔ M.val) :=
    sup_le_sup_left le_sup_right _
  have hr := Submodule.finrank_mono ht
  unfold hit ov
  omega

theorem join_dim (U : Submodule K E) (x : E) :
    finrank K (join U x) = finrank K U + (if x ∈ U then 0 else 1) := by
  rw [join,Sidorenko.finrank_insert]
  simp [Sidorenko.indicator]

theorem ov_join_le (U : Submodule K E) (M : Lag ω) (x : E) :
    ov (join U x) M ≤ ov U M + 1 := by
  have a := finrank_sup_add_finrank_inf_eq (join U x) M.val
  have b := finrank_sup_add_finrank_inf_eq U M.val
  have hm : (U ⊔ M.val : Submodule K E) ≤ join U x ⊔ M.val :=
    sup_le_sup_right le_sup_right _
  have hr := Submodule.finrank_mono hm
  have h := join_dim U x
  unfold ov
  split at h <;> omega

theorem ov_join_eq (U : Submodule K E) (M : Lag ω) (x : E)
    (hx : x ∉ U ⊔ M.val) : ov (join U x) M = ov U M := by
  have a := finrank_sup_add_finrank_inf_eq (join U x) M.val
  have b := finrank_sup_add_finrank_inf_eq U M.val
  have hn : x ∉ U := fun h => hx ((le_sup_left : U ≤ U ⊔ M.val) h)
  have h : join U x ⊔ M.val = join (U ⊔ M.val) x := sup_assoc .. 
  rw [h,join_dim,join_dim,ite_eq_right hx,ite_eq_right hn] at a
  unfold ov
  omega

theorem ov_join_self (U : Submodule K E) (M : Lag ω) (x : E)
    (hx : x ∈ M.val) :
    finrank K (join U x) ≤ finrank K U + ov (join U x) M := by
  have a := finrank_sup_add_finrank_inf_eq (join U x) M.val
  have b := finrank_sup_add_finrank_inf_eq U M.val
  have h : join U x ⊔ M.val = U ⊔ M.val := by
    rw [join,sup_assoc,sup_eq_right.mpr]
    exact (span_singleton_le_iff_mem ..).mpr ((le_sup_right : M.val ≤ U ⊔ M.val) hx)
  rw [h] at a
  unfold ov
  omega


end
end StarCount
