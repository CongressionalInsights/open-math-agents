import Lean

namespace AffinePatchClosure

inductive Mark where
  | a (i : Fin 7) | b (i : Fin 5) | c (i : Fin 8)
  deriving DecidableEq

structure Step where
  u : Nat
  v : Nat
  next : Mark

def seeds : List Mark := [.a 0,.a 1,.a 2,.a 3,.b 0,.b 1,.b 2,.c 1,.c 2]

def steps : List Step :=
  [⟨0,0,.c 3⟩,⟨1,0,.c 4⟩,⟨0,1,.b 3⟩,⟨1,1,.c 5⟩,⟨2,0,.a 4⟩,
   ⟨0,2,.b 4⟩,⟨2,1,.c 6⟩,⟨3,0,.a 5⟩,⟨2,2,.c 7⟩,⟨4,0,.a 6⟩]

def grid (s : Step) : List Mark :=
  [0,1,2].flatMap fun i : Nat =>
    [Mark.a (Fin.ofNat 7 (s.u+i)), Mark.b (Fin.ofNat 5 (s.v+i)),
     Mark.c (Fin.ofNat 8 (s.u+s.v+1+i))]

def anchors : List Mark := [.a 0,.a 1,.a 2,.a 3,.a 4,.a 5,.a 6]

/-- Check bounds before finite indexing, and check exactly one missing position. -/
def check (known : List Mark) : List Step → Bool
  | [] => decide (∀ m ∈ anchors, m ∈ known)
  | s :: rest =>
    decide (s.u+2 < 7 ∧ s.v+2 < 5 ∧ s.u+s.v+3 < 8 ∧
      (grid s).filter (fun m => decide (m ∉ known)) = [s.next]) &&
    check (s.next :: known) rest

theorem table_valid : check seeds steps = true := by decide

/-- Interpret the checked dependencies under any vanishing predicate and
the one-position exchange rule for each of the ten specified grids. -/
theorem seven_anchors (V : Mark → Prop) (seed : ∀ m ∈ seeds, V m)
    (exchange : ∀ s ∈ steps, (∀ m ∈ grid s, m ≠ s.next → V m) → V s.next) :
    ∀ m ∈ anchors, V m := by
  have go (rest : List Step) (known : List Mark) (sub : ∀ s ∈ rest, s ∈ steps)
      (valid : check known rest = true) (allKnown : ∀ m ∈ known, V m) :
      ∀ m ∈ anchors, V m := by
    induction rest generalizing known with
    | nil =>
      have last : ∀ m ∈ anchors, m ∈ known := of_decide_eq_true valid
      exact fun m hm => allKnown m (last m hm)
    | cons s tail ih =>
      simp only [check, Bool.and_eq_true, decide_eq_true_eq] at valid
      have forced := exchange s (sub s (by simp)) (by
        intro m hm different
        apply allKnown
        apply Classical.byContradiction
        intro absent
        have mem : m ∈ (grid s).filter (fun x => decide (x ∉ known)) :=
          List.mem_filter.mpr ⟨hm,decide_eq_true absent⟩
        rw [valid.1.2.2.2] at mem
        exact different (List.mem_singleton.mp mem))
      apply ih (s.next :: known) (fun x hx => sub x (List.mem_cons_of_mem _ hx)) valid.2
      intro x hx
      rcases List.mem_cons.mp hx with h | h
      · exact h ▸ forced
      · exact allKnown x h
  exact go steps seeds (fun _ h => h) table_valid seed

end AffinePatchClosure
