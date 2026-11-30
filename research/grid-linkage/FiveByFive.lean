import ConicPatch

namespace FiveByFive

open CubicProjectiveGrid CubicExchange AffinePatchClosure PatchGridAdapter
open scoped Matrix

private def schedule : List Step :=
  [⟨0,0,.c 3⟩,⟨1,0,.c 4⟩,⟨0,1,.b 3⟩,⟨1,1,.c 5⟩,
   ⟨2,0,.a 4⟩,⟨2,1,.c 6⟩,⟨0,2,.b 4⟩,⟨2,2,.c 7⟩]

def target : List Mark := [.a 0,.a 1,.a 2,.a 3,.a 4,.b 0,.b 1,.b 2,.b 3,.b 4,
                           .c 1,.c 2,.c 3,.c 4,.c 5,.c 6,.c 7]

private def valid (known : List Mark) : List Step → Bool
  | [] => decide (∀ m ∈ target, m ∈ known)
  | s :: rest =>
    decide (∀ m ∈ grid s, m ≠ s.next → m ∈ known) && valid (s.next :: known) rest

private theorem propagate (Vanish : Mark → Prop)
    (seed : ∀ m ∈ seeds, Vanish m)
    (force : ∀ s ∈ schedule, (∀ m ∈ grid s, m ≠ s.next → Vanish m) → Vanish s.next) :
    ∀ m ∈ target, Vanish m := by
  have go (ss : List Step) (known : List Mark) (sub : ∀ s ∈ ss, s ∈ schedule)
      (ok : valid known ss = true) (h : ∀ m ∈ known, Vanish m) :
      ∀ m ∈ target, Vanish m := by
    induction ss generalizing known with
    | nil => exact fun m hm => h m (of_decide_eq_true ok m hm)
    | cons s tail ih =>
      simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
      have next := force s (sub _ (by simp)) (fun m hm ne => h m (ok.1 m hm ne))
      apply ih (s.next :: known) (fun t ht => sub _ (List.mem_cons_of_mem _ ht)) ok.2
      intro m hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact next
      · exact h _ hm
  exact go schedule seeds (fun _ h => h) (by decide) seed

def inWindow (e : Cell) := e.1 < 5 ∧ e.2 < 5

/-- Only the first five rows and columns supply incidence assumptions.
Unused entries of P and L may be filled arbitrarily. -/
structure Window (P : Mark → V) (L : Cell → Line) : Prop where
  proper : ∀ e, inWindow e → L e ≠ 0
  distinct : ∀ e f, inWindow e → inWindow f → e ≠ f → (L e).ker ≠ (L f).ker
  incident : ∀ e, inWindow e → ∀ m ∈ labels e, m ∈ target → L e (P m) = 0
  points : ∀ m ∈ target, ∀ n ∈ target, m ≠ n → LinearIndependent ℝ ![P m,P n]

private theorem exchange (h : Form) (P : Mark → V) (L : Cell → Line)
    (w : Window P L) (s : Step) (hs : s ∈ schedule)
    (known : ∀ m ∈ grid s, m ≠ s.next → eval h (triple (P m)) = 0) :
    eval h (triple (P s.next)) = 0 := by
  have bounds : s.u ≤ 2 ∧ s.v ≤ 2 := (by decide : ∀ t ∈ schedule, t.u ≤ 2 ∧ t.v ≤ 2) _ hs
  have inside := (by decide : ∀ t ∈ schedule, ∀ m ∈ grid t, m ∈ target) _ hs
  have idx : s ∈ steps := by
    simp only [schedule,steps,List.mem_cons,List.not_mem_nil,or_false] at hs ⊢
    tauto
  obtain ⟨u,v,last,hits,inj⟩ := all_indexed s idx
  have r (i : Fin 3) : inWindow (rowCell s i) := by
    simp only [inWindow,rowCell]; constructor <;> omega
  have c (i : Fin 3) : inWindow (colCell s i) := by
    simp only [inWindow,colCell]; constructor <;> omega
  let M := fun i j => meet s (i+u) (j+v)
  have mem (i j) : M i j ∈ target := inside _ (hits i j).2.2.2.2.2
  change M 2 2 = s.next at last
  rw [← last]
  apply projective_ninth h (fun i => L (rowCell s (i+u))) (fun j => L (colCell s (j+v)))
    (fun i j => P (M i j))
  · exact fun _ => w.proper _ (r _)
  · exact fun _ => w.proper _ (c _)
  · exact fun i j => w.distinct _ _ (r _) (c _) (hits i j).2.2.1
  · exact fun i j => w.incident _ (r _) _ (hits i j).2.2.2.1 (mem i j)
  · exact fun i j => w.incident _ (c _) _ (hits i j).2.2.2.2.1 (mem i j)
  · exact fun i j k l ne => w.points _ (mem i j) _ (mem k l) (inj i j k l ne)
  · intro i j ne
    exact known _ (hits i j).2.2.2.2.2 (last ▸ inj i j 2 2 ne)

theorem window_cubic (P : Mark → V) (L : Cell → Line) (w : Window P L) :
    ∃ h : Form, (∃ v, eval h (triple v) ≠ 0) ∧ ∀ m ∈ target, eval h (triple (P m)) = 0 := by
  let marks : Fin 9 → Mark := ![.a 0,.a 1,.a 2,.a 3,.b 0,.b 1,.b 2,.c 1,.c 2]
  obtain ⟨h,nonzero,zeros⟩ := ConicPatch.nine_point_cubic (P ∘ marks)
  refine ⟨h,nonzero,propagate _ ?_ (exchange h P L w)⟩
  intro m hm
  obtain ⟨i,rfl⟩ := (by decide : ∀ x ∈ seeds, ∃ i, marks i = x) m hm
  exact zeros i

end FiveByFive
