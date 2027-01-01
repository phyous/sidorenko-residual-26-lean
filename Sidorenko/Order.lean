/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/- Revised January 1, 2027. Dynamic degree order, union-slot test. -/
import Sidorenko.Schedule

namespace Sidorenko
open List

def terminal (_D _m : Nat) (_e : Pair) : Bool := false
def same (e : Pair) (ls : List Pair) := (ls.map (own e)).sum
def cover (e : Pair) (ls : List Pair) :=
  ls.countP fun f => touches e.1 f || touches e.2 f
def dup (es : List Pair) := es.flatMap (fun e => [e,e])

def goodSlot (m : Nat) (A : List Pair) (e : Pair) (B : List Pair) :=
  cover e A + deg B e.1 ≤ m + 5 ∧
  cover e A + deg B e.2 ≤ m + 5 ∧
  A.length + cover e A + deg B e.1 + deg B e.2 ≤ 2*m + 10

theorem slotParts (G A B : List Pair) (e : Pair) (hs : A ++ e::B = dup G) :
    ∃ P Q, G = P++e::Q ∧
      (A = dup P ∧ B = e::dup Q ∨ A = dup P ++ [e] ∧ B = dup Q) := by
  induction G generalizing A with
  | nil => simp [dup] at hs
  | cons f G ih =>
    change A ++ e :: B = f::f::dup G at hs
    rcases A with _|⟨a,_|⟨b,A⟩⟩
    · simp only [nil_append,cons.injEq] at hs
      obtain ⟨rfl,rfl⟩ := hs
      exact ⟨[],G,rfl,Or.inl ⟨rfl,rfl⟩⟩
    · simp only [cons_append,nil_append,cons.injEq] at hs
      obtain ⟨rfl,rfl,rfl⟩ := hs
      exact ⟨[],G,rfl,Or.inr ⟨rfl,rfl⟩⟩
    simp only [cons_append,cons.injEq] at hs
    obtain ⟨rfl,rfl,hs⟩ := hs
    obtain ⟨P,Q,rfl,h⟩ := ih A hs
    refine ⟨_::P,Q,rfl,?_⟩
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,rfl⟩

theorem dup_facts (e : Pair) (P : List Pair) :
    (dup P).length = 2 * P.length ∧
    (∀ v : Point, deg (dup P) v = 2 * deg P v) ∧
    cover e (dup P) ≤ 2 * deg P e.1 + 2 * deg P e.2 := by
  induction P with
  | nil => simp [dup,cover,deg]
  | cons f P ih =>
    obtain ⟨hlen,hdeg,hcover⟩ := ih
    have h : dup (f::P) = f::f::dup P := rfl
    rw [h]
    refine ⟨by rw [length_cons,length_cons,hlen,length_cons]; omega,?_,?_⟩
    · intro v
      rw [deg_cons,deg_cons,deg_cons,hdeg]
      omega
    · rw [deg_cons,deg_cons]
      unfold cover at *
      cases hx : touches e.1 f <;> cases hy : touches e.2 f <;>
        simp [incident,hx,hy] <;> omega

variable {V : Type*} [AddCommGroup V]

def placedActiveCount (basis : Pair → Option (V × V)) : Nat :=
  allowed.countP fun e => (basis e).isSome

theorem roster_size (basis : Pair → Option (V × V)) :
    (roster basis).length = placedActiveCount basis := by
  rw [placedActiveCount,countP_eq_length_filter]
  exact (ordered_perm _).length_eq

theorem roster_order (basis : Pair → Option (V × V)) :
    (roster basis).Pairwise (fun f e => score (roster basis) e ≤ score (roster basis) f) := by
  let G := allowed.filter fun e => (basis e).isSome
  let le : Pair → Pair → Bool := fun e f => decide (score G e ≥ score G f)
  have ht : ∀ x y z, le x y → le y z → le x z := by simp [le]; grind
  have ha : ∀ x y, le x y || le y x := by simp [le]; grind
  have he (e : Pair) : score (roster basis) e = score G e := by
    unfold score deg roster
    rw [(ordered_perm _).countP_eq _,(ordered_perm _).countP_eq _]
  simp_rw [he]
  have hi := List.pairwise_mergeSort ht ha G
  simp only [le,decide_eq_true_eq] at hi
  exact hi

theorem placed_edges (basis : Pair → Option (V × V)) :
    (placed basis).reverse.map Prod.fst = dup (roster basis) := by
  rw [placed,reverse_reverse]
  suffices ∀ G : List Pair, G ⊆ roster basis →
      (G.flatMap (pairSlots basis)).map Prod.fst = dup G from this _ (fun _ h => h)
  intro G
  induction G with
  | nil => simp [dup]
  | cons e G ih =>
    intro hs
    specialize ih (fun f hf => hs (mem_cons_of_mem e hf))
    have hb := (roster_active basis (hs (mem_cons_self ..))).2
    cases hx : basis e with
    | none => simp [hx] at hb
    | some pair =>
      rw [flatMap_cons,map_append,ih]
      rcases pair with ⟨x,y⟩
      simp [pairSlots,hx,dup]

theorem placed_length_eq_activeCount (basis : Pair → Option (V × V)) :
    (placed basis).length = 2 * placedActiveCount basis := by
  have hb := congrArg List.length (placed_edges basis)
  simpa only [length_map,length_reverse,(dup_facts (0,1) _).1, roster_size] using hb

theorem slotCheck (basis : Pair → Option (V × V))
    (later base : List (Entry V)) (e : Pair) (x : V)
    (h : later ++ (e,x)::base = placed basis) :
    goodSlot (placedActiveCount basis) (base.map Prod.fst).reverse e
      (later.map Prod.fst).reverse := by
  have hed := placed_edges basis
  rw [← h,reverse_append,reverse_cons,map_append,map_append,map_reverse,map_reverse,
    map_cons,map_nil,append_assoc,singleton_append] at hed
  obtain ⟨P,Q,hg,hslot⟩ := slotParts _ _ _ _ hed
  let R := P ++ [e]
  have heq : roster basis = R++Q := by rw [hg]; simp [R]
  have hn := roster_nodup basis
  have ha : roster basis ⊆ allowed := fun _ hf => (roster_active basis hf).1
  have ho := roster_order basis
  have hm := roster_size basis
  rw [heq] at hn ha ho hm
  have hr : ∀ f ∈ R, score (R++Q) e ≤ score (R++Q) f := by
    rw [show R++Q = P++e::Q by simp [R]] at ho ⊢
    intro f hf
    rcases List.mem_append.mp hf with hf|hf
    · exact (List.pairwise_append.mp ho).2.2 f hf e (mem_cons_self ..)
    · simp only [List.mem_singleton] at hf
      exact le_of_eq (by rw [hf])
  have hd := double_limit hn (by simp [R]) ha hr
  have he : incident e.1 e = 1 ∧ incident e.2 e = 1 := by simp [incident,touches]
  have hl : 1 ≤ deg (R++Q) e.1 := by
    simp only [R,deg_append,deg_cons,he.1]; omega
  have hr' : 1 ≤ deg (R++Q) e.2 := by
    simp only [R,deg_append,deg_cons,he.2]; omega
  have hsub : R ⊆ R++Q := fun _ hf => mem_append_left _ hf
  have hs := single_limit (nodup_append.mp hn).1 hn hsub ha e.1 e.2 hl hr
  have ht := single_limit (nodup_append.mp hn).1 hn hsub ha e.2 e.1 hr'
    (fun f hf => by rw [Nat.add_comm]; exact hr f hf)
  have hnil (v : Point) : deg [] v = 0 := rfl
  simp only [R,length_append,length_cons,length_nil,score,deg_append,deg_cons,he.1,he.2,
    hnil] at hd hs ht hm
  obtain ⟨hP,_,hA⟩ := dup_facts e P
  have hB := (dup_facts e Q).2.1
  unfold goodSlot
  rcases hslot with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rw [h₁,h₂]
    simp only [deg_cons,hB,he.1,he.2]
    omega
  · have hc : cover e (dup P ++ [e]) = cover e (dup P) + 1 := by
      simp [cover,touches]
    rw [h₁,h₂,hc,length_append,length_cons,length_nil,hB,hB]
    omega

end Sidorenko
