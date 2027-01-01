/- January 1, 2027. Apache-2.0. See LICENSE and NOTICE. -/
import Bridge.Mass

namespace StarCount
open Module Submodule OAI.SidorenkoCounterexample
open scoped BigOperators
noncomputable section
open Classical

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
variable {ω : LinearMap.BilinForm K E}

theorem pair_step {D b j : ℕ} (U : Submodule K E) (L : Lag ω) (ls : List (Lag ω))
    (hlen : ls.length ≤ 4) (hj : j ≤ 1)
    (hstep : ∀ M ∈ ls, ov L.val M + 2 * finrank K U + ls.length + 1 ≤ D + j)
    (hnext : ∀ T : Submodule K E, finrank K T ≤ finrank K U + 2 → Plan D T ls b) :
    Plan D U (L::L::ls) (b+j+1) := by
  apply Plan.step L [L] ls (b := b+j) 0 hlen
  · intro M hM
    specialize hstep M hM
    omega
  intro x hx
  apply Plan.step L [] ls (b := b) j hlen
  · intro M hM
    specialize hstep M hM
    have ha := ov_join_self U L x hx
    have hb := join_dim U x
    split at hb <;> omega
  intro y _
  apply hnext
  have ha := join_dim U x
  have hb := join_dim (join U x) y
  split at ha <;> split at hb <;> omega

def cap (D : ℕ) := if D ≤ 9 then 4 else 5
def slip (D : ℕ) := if D = 8 then 1 else 0

def ready (D : ℕ) : List (Lag ω) → Prop
  | [] | [_] => True
  | [L,M] => ov L.val M ≤ cap D
  | [L,M,N] => ov L.val M ≤ cap D ∧ ov L.val N ≤ cap D ∧ ov M.val N ≤ 2
  | _ => False

def twice (ls : List (Lag ω)) := ls.flatMap (fun L => [L,L])
def allowance (D m : ℕ) := if D = 8 then 2*m else m

theorem last_pair {D : ℕ} (U : Submodule K E) (L : Lag ω) : Plan D U [L,L] 1 := by
  exact pair_step U L [] (b:=0) (j:=0) (by simp) (by decide) (by simp)
    (fun T _ => Plan.stop T)

theorem ready_plan {D : ℕ} (hd : 8 ≤ D) {ls : List (Lag ω)} (hr : ready D ls) :
    ∃ b ≤ allowance D ls.length, Plan D ⊥ (twice ls) b ∧ (twice ls).length ≤ 6 := by
  have hj : slip D ≤ 1 := by unfold slip; split <;> omega
  have hc : cap D + 5 ≤ D + slip D := by unfold cap slip; split_ifs <;> omega
  have ht : 9 ≤ D + slip D := by unfold slip; split <;> omega
  rcases ls with _ | ⟨L,ls⟩
  · exact ⟨0, by simp [allowance], Plan.stop _, by simp [twice]⟩
  rcases ls with _ | ⟨M,ls⟩
  · exact ⟨1, by simp [allowance]; split <;> omega, last_pair _ L, by simp [twice]⟩
  rcases ls with _ | ⟨N,ls⟩
  · change ov L.val M ≤ cap D at hr
    refine ⟨1+slip D+1, ?_, ?_, by simp [twice]⟩
    · simp only [allowance,slip,List.length_cons,List.length_nil]; split_ifs <;> omega
    exact pair_step ⊥ L [M,M] (by simp) hj
      (by simp only [List.mem_cons,List.not_mem_nil, or_false,or_self]
          rintro _ rfl
          simp only [List.length_cons,List.length_nil,finrank_bot]
          omega)
      (fun T _ => last_pair T M)
  rcases ls with _ | ⟨P,ls⟩
  · change ov L.val M ≤ cap D ∧ ov L.val N ≤ cap D ∧ ov M.val N ≤ 2 at hr
    refine ⟨1+slip D+1+slip D+1, ?_, ?_, by simp [twice]⟩
    · simp only [allowance,slip,List.length_cons,List.length_nil]; split_ifs <;> omega
    apply pair_step ⊥ L [M,M,N,N] (by simp) hj
    · intro W hW
      simp only [List.length_cons,List.length_nil,finrank_bot]
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hW
      rcases hW with rfl|rfl|rfl|rfl <;> omega
    intro V hV
    rw [finrank_bot] at hV
    apply pair_step V M [N,N] (by simp) hj
    · intro W hW
      simp only [List.length_cons,List.length_nil]
      simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at hW
      subst W
      omega
    exact fun T _ => last_pair T N
  · exact False.elim hr

end
end StarCount
