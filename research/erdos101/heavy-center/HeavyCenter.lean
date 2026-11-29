import Std

namespace Erdos101HeavyCenter

abbrev Point := Int × Int

def parabola (s a : Int) : Point := (s*a, s*a*a)
def scale (color : Bool) : Int := if color then 2 else 1

def det (p q r : Point) : Int :=
  (q.1-p.1)*(r.2-p.2) - (q.2-p.2)*(r.1-p.1)

theorem parabola_determinant (s a b c : Int) :
    det (parabola s a) (parabola s b) (parabola s c) =
      s*s*(b-a)*(c-a)*(c-b) := by
  unfold det parabola
  grind

private theorem three_equal_colors (f : Fin 5 → Bool) :
    ∃ i j k : Fin 5, i < j ∧ j < k ∧ f i = f j ∧ f j = f k := by
  have enum : ∀ a b c d e : Bool, ∃ i j k : Fin 5, i < j ∧ j < k ∧
      [a,b,c,d,e][i.val]! = [a,b,c,d,e][j.val]! ∧
      [a,b,c,d,e][j.val]! = [a,b,c,d,e][k.val]! := by decide
  have atIndex (i : Fin 5) : [f 0,f 1,f 2,f 3,f 4][i.val]! = f i := by
    match i with
    | 0 | 1 | 2 | 3 | 4 => rfl
  obtain ⟨i,j,k,hij,hjk,h1,h2⟩ := enum (f 0) (f 1) (f 2) (f 3) (f 4)
  exact ⟨i,j,k,hij,hjk,by simpa only [atIndex] using h1,by simpa only [atIndex] using h2⟩

/-- Among any five distinct points of these two parabolas are three with
nonzero signed area. The origin is allowed on either parabola. -/
theorem no_five (color : Fin 5 → Bool) (t : Fin 5 → Int)
    (distinct : ∀ i j, i ≠ j →
      parabola (scale (color i)) (t i) ≠ parabola (scale (color j)) (t j)) :
    ∃ i j k, det (parabola (scale (color i)) (t i))
      (parabola (scale (color j)) (t j)) (parabola (scale (color k)) (t k)) ≠ 0 := by
  obtain ⟨i,j,k,hij,hjk,cij,cjk⟩ := three_equal_colors color
  have diff (a b : Fin 5) (hab : a < b) (hc : color a = color b) : t a ≠ t b := by
    intro h
    exact distinct a b (Fin.ne_of_lt hab) (by rw [hc,h])
  have d1 := diff i j hij cij
  have d2 := diff i k (Fin.lt_trans hij hjk) (cij.trans cjk)
  have d3 := diff j k hjk cjk
  refine ⟨i,j,k,?_⟩
  rw [← cjk, ← cij, parabola_determinant]
  have hs : scale (color i) ≠ 0 := by cases color i <;> decide
  intro h
  repeat rw [Int.mul_eq_zero] at h
  omega

theorem centered_iff (a b : Int) (ha : 0 < a) (hb : 0 < b) :
    det (0,0) (parabola 1 a) (parabola 2 b) = 0 ↔ a = b := by
  have h : det (0,0) (parabola 1 a) (parabola 2 b) = 2*a*b*(b-a) := by
    unfold det parabola
    grind
  rw [h]
  constructor
  · intro hz
    have hp : 0 < 2*a*b := Int.mul_pos (Int.mul_pos (by decide) ha) hb
    rcases Int.mul_eq_zero.mp hz with h0 | h0 <;> omega
  · rintro rfl
    simp

theorem disjoint_positive (a b : Int) (ha : 0 < a) (hb : 0 < b) :
    parabola 1 a ≠ parabola 2 b := by
  intro h
  have he := (centered_iff a b ha hb).mp (by rw [h]; unfold det; grind)
  have hx := congrArg Prod.fst h
  simp [parabola] at hx
  omega

def parameter {n : Nat} (i : Fin n) : Int := (i.val : Int) + 1

def Secant (n : Nat) := {p : Fin n × Fin n //
  det (0,0) (parabola 1 (parameter p.1)) (parabola 2 (parameter p.2)) = 0}

/-- A bijection between n indices and the entire fiber of indexed secant pairs. -/
theorem fiber_bijection (n : Nat) :
    ∃ f : Fin n → Secant n, ∃ g : Secant n → Fin n,
      (∀ i, g (f i) = i) ∧ (∀ p, f (g p) = p) := by
  have pos (i : Fin n) : 0 < parameter i := by unfold parameter; omega
  let f (i : Fin n) : Secant n := ⟨(i,i),(centered_iff _ _ (pos i) (pos i)).mpr rfl⟩
  refine ⟨f, fun p => p.val.1, fun _ => rfl, ?_⟩
  rintro ⟨⟨i,j⟩,hp⟩
  have h := (centered_iff _ _ (pos i) (pos j)).mp hp
  have he : i = j := by apply Fin.ext; unfold parameter at h; omega
  subst j
  rfl

/-- Integer form of the failure at eta = 1/2, for every positive sample size. -/
theorem violates_half (n : Nat) (hn : 0 < n) : n*n < 2*(n*n) := by
  have h := Nat.mul_pos hn hn
  omega


/-- Each carrier at the center has a number of admissible endpoint pairs.
This counts ordered choices from distinct carriers. -/
def crossCount : List Nat → Nat
  | [] => 0
  | a :: rest => 2*a*rest.sum + crossCount rest

theorem cross_decomposition (counts : List Nat) :
    crossCount counts + (counts.map (fun a => a*a)).sum = counts.sum * counts.sum := by
  induction counts with
  | nil => rfl
  | cons a rest ih =>
    simp only [crossCount, List.map_cons, List.sum_cons]
    grind

theorem cross_bounds (counts : List Nat) (cap : ∀ a ∈ counts, a ≤ 2) :
    crossCount counts ≤ counts.sum*counts.sum ∧
      counts.sum*counts.sum ≤ crossCount counts + 2*counts.sum := by
  have diagonal : (counts.map (fun a => a*a)).sum ≤ 2*counts.sum := by
    induction counts with
    | nil => simp
    | cons a rest ih =>
      have ha := cap a (by simp)
      have hr := ih (fun b hb => cap b (by simp [hb]))
      simpa only [List.map_cons, List.sum_cons, Nat.mul_add] using
        Nat.add_le_add (Nat.mul_le_mul_right a ha) hr
  have decom := cross_decomposition counts
  omega

theorem counterexample_cross_count (n : Nat) :
    crossCount (List.replicate n 1) + n = n*n := by
  have hs (m : Nat) : (List.replicate m 1).sum = m := by
    induction m with
    | zero => rfl
    | succ m ih => simp [List.replicate_succ, ih, Nat.add_comm]
  have hd (m : Nat) : ((List.replicate m 1).map (fun a : Nat => a*a)).sum = m := by
    simp [hs]
  simpa only [hs, hd] using cross_decomposition (List.replicate n 1)

end Erdos101HeavyCenter
