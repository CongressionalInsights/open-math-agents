import Mathlib

/-! Finite counting steps of the dense cubic argument. A walk may repeat a
vertex. Its ordered edge labels still determine its two intermediate vertices
once the endpoints have been fixed. -/
namespace DenseCubic
open scoped Pointwise Classical
open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- A lower bound on the number of three-edge walks for *every* endpoint
pair bounds the unrestricted sumset of those endpoints. -/
theorem sumset_of_walks (A B X Y C : Finset G) (E : G → G → Prop)
    (hlabel : ∀ x y, E x y → x + y ∈ C)
    (t : ℕ) (hwalk : ∀ x ∈ X, ∀ y ∈ Y,
      t ≤ ((A ×ˢ B).filter fun q => E x q.2 ∧ E q.1 q.2 ∧ E q.1 y).card) :
    (X + Y).card * t ≤ C.card ^ 3 := by
  classical
  let tags := C ×ˢ (C ×ˢ C)
  let alt (q : G × G × G) := q.1 - q.2.1 + q.2.2
  have hf (s) (hs : s ∈ X + Y) : t ≤ (tags.filter fun q => alt q = s).card := by
    obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp hs
    refine (hwalk x hx y hy).trans (Finset.card_le_card_of_injOn
      (fun q : G × G => (x + q.2, q.1 + q.2, q.1 + y)) ?_ ?_)
    · intro q hq
      obtain ⟨_,h₁,h₂,h₃⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hlabel _ _ h₁,
        Finset.mem_product.mpr ⟨hlabel _ _ h₂,hlabel _ _ h₃⟩⟩, by dsimp [alt]; abel⟩
    · intro q _ r _ heq
      apply Prod.ext
      · exact add_right_cancel (congrArg (fun z : G × G × G => z.2.2) heq)
      · exact add_left_cancel (congrArg (fun z : G × G × G => z.1) heq)
  calc
    (X + Y).card * t = ∑ _s ∈ X + Y, t := by simp
    _ ≤ _ := Finset.sum_le_sum hf
    _ = _ := Finset.sum_card_fiberwise_eq_card_filter tags (X + Y) alt
    _ ≤ tags.card := Finset.card_filter_le ..
    _ = C.card ^ 3 := by simp [tags]; ring

variable {α β : Type*}
open scoped Classical

private noncomputable def ind (P : Prop) : ℝ := if P then 1 else 0

private theorem ind_nonneg (P : Prop) : 0 ≤ ind P := by
  unfold ind
  split <;> norm_num

/-- Edge mass in the induced bipartite subgraph. -/
noncomputable def edges (E : α → β → Prop) (X : Finset α) (Y : Finset β) : ℝ :=
  ∑ x ∈ X, ∑ y ∈ Y, ind (E x y)

private theorem cols (E : α → β → Prop) (X : Finset α) (Y : Finset β) :
    edges E X Y = ∑ y ∈ Y, ∑ x ∈ X, ind (E x y) := Finset.sum_comm

private theorem sum_ind (S : Finset α) (P : α → Prop) [DecidablePred P] :
    ∑ x ∈ S, ind (P x) = ((S.filter P).card : ℝ) := by
  rename_i inst
  have eq : inst = fun x => Classical.propDecidable (P x) := Subsingleton.elim _ _
  subst inst
  simp [ind, Finset.sum_boole]

/-- Discarding low-degree right vertices costs at most their degree threshold
times the size of the right shore, measured in original edges. -/
theorem retain_edges (E : α → β → Prop) (X X' : Finset α) (B : Finset β)
    (hsub : X' ⊆ X) (degree threshold : ℝ) (ht : 0 ≤ threshold)
    (hrow : ∀ x ∈ X', degree ≤ ((B.filter (E x)).card : ℝ)) :
    let Y := B.filter fun y => threshold ≤ ((X.filter fun x => E x y).card : ℝ)
    degree * X'.card - threshold * B.card ≤ edges E X' Y := by
  classical
  dsimp only
  let high (y : β) := threshold ≤ ((X.filter fun x => E x y).card : ℝ)
  have rowBound : degree * X'.card ≤ edges E X' B := by
    unfold edges
    rw [mul_comm]
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_le_sum (s := X') (fun x hx => (hrow x hx).trans_eq (sum_ind B (E x)).symm)
  have lowBound : edges E X' (B.filter fun y => ¬ high y) ≤ threshold * B.card := by
    rw [cols, mul_comm]
    calc
      _ ≤ ∑ _y ∈ B.filter (fun y => ¬ high y), threshold := by
        apply Finset.sum_le_sum
        intro y hy
        rw [sum_ind]
        have hcard := Finset.card_le_card (Finset.filter_subset_filter (fun x => E x y) hsub)
        exact (Nat.cast_le.mpr hcard).trans (le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hy).2))
      _ ≤ ∑ _y ∈ B, threshold :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) (fun _ _ _ => ht)
      _ = _ := by simp
  have split := Finset.sum_filter_add_sum_filter_not B high (fun y => ∑ x ∈ X', ind (E x y))
  rw [← cols, ← cols, ← cols] at split
  change degree * X'.card - threshold * B.card ≤ edges E X' (B.filter high)
  linarith

/-- A deterministic averaging form of the neighborhood selection. The two
input counts are the total degree and total number of bad ordered pairs in
the right neighborhoods. -/
theorem select_neighborhood (B : Finset β) (N bad : β → ℝ) (m d g : ℝ)
    (hm : 0 < m) (hd : 0 < d) (hg : 0 < g) (hB : (B.card : ℝ) ≤ m) (hne : B.Nonempty)
    (hdeg : d*m^2 ≤ ∑ b ∈ B, N b) (hbad : ∑ b ∈ B, bad b ≤ g*m^3)
    (hpos : ∀ b ∈ B, 0 ≤ bad b) :
    ∃ b ∈ B, d*m/2 ≤ N b ∧ d*bad b ≤ 2*g*m*N b := by
  classical
  let score (b : β) := 2*g*m*N b - d*bad b
  have avg : ∑ b ∈ B, g*d*m^2 ≤ ∑ b ∈ B, score b := by
    simp only [score, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left hdeg (show 0 ≤ 2*g*m by positivity),
      mul_le_mul_of_nonneg_left hbad hd.le,
      mul_le_mul_of_nonneg_right hB (show 0 ≤ g*d*m^2 by positivity)]
  obtain ⟨b,hb,h⟩ : ∃ b ∈ B, g*d*m^2 ≤ score b := by
    by_contra! h
    exact (not_lt_of_ge avg) (Finset.sum_lt_sum_of_nonempty hne h)
  refine ⟨b,hb,?_,?_⟩
  · by_contra! hn
    have := mul_lt_mul_of_pos_left hn (show 0 < 2*g*m by positivity)
    dsimp [score] at h
    nlinarith [mul_nonneg hd.le (hpos b hb)]
  · dsimp [score] at h
    linarith [show 0 ≤ g*d*m^2 by positivity]

/-- Double counting ordered bad pairs of neighbors. -/
private theorem count_common (A : Finset α) (B : Finset β) (E : α → β → Prop)
    (bad : α → α → Prop) :
    let N := fun b => A.filter (fun x => E x b)
    ∑ b ∈ B, edges bad (N b) (N b) =
    ∑ x ∈ A, ∑ z ∈ A, if bad x z then
      ((B.filter fun b => E x b ∧ E z b).card : ℝ) else 0 := by
  classical
  dsimp only
  unfold edges
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  simp_rw [Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z hz
  split_ifs with h
  · rw [← sum_ind B (fun b => E x b ∧ E z b)]
    apply Finset.sum_congr rfl
    intro b hb
    by_cases h₁ : E x b <;> by_cases h₂ : E z b <;> simp [ind,h,h₁,h₂]
  · apply Finset.sum_eq_zero
    intro b hb
    simp [ind,h]

/-- Counting walks by their intermediate left vertex. -/
private theorem count_walks (A : Finset α) (B : Finset β) (E : α → β → Prop)
    (x : α) (y : β) :
    (((A ×ˢ B).filter fun q => E x q.2 ∧ E q.1 q.2 ∧ E q.1 y).card : ℝ) =
    ∑ z ∈ A, if E z y then ((B.filter fun b => E x b ∧ E z b).card : ℝ) else 0 := by
  classical
  rw [← sum_ind (A ×ˢ B) (fun q => E x q.2 ∧ E q.1 q.2 ∧ E q.1 y), Finset.sum_product]
  apply Finset.sum_congr rfl
  intro z hz
  split_ifs with h
  · rw [← sum_ind B (fun b => E x b ∧ E z b)]
    simp [h]
  · simp [h,ind]

private theorem prune (A : Finset α) (B : Finset β) (E : α → β → Prop)
    (q : ℝ) (hq : 0 ≤ q) :
    let A₀ := A.filter fun x => q ≤ ((B.filter (E x)).card : ℝ)
    edges E A B - q * A.card ≤ edges E A₀ B := by
  classical
  let p (x : α) := q ≤ ((B.filter (E x)).card : ℝ)
  have split := Finset.sum_filter_add_sum_filter_not A p (fun x => ∑ y ∈ B, ind (E x y))
  have low : ∑ x ∈ A.filter (fun x => ¬p x), ∑ y ∈ B, ind (E x y) ≤ ∑ _x ∈ A, q := by
    calc
      _ ≤ ∑ _x ∈ A.filter (fun x => ¬p x), q := by
        apply Finset.sum_le_sum
        intro x hx
        rw [sum_ind]
        exact (lt_of_not_ge (Finset.mem_filter.mp hx).2).le
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) (fun _ _ _ => hq)
  simp only [Finset.sum_const, nsmul_eq_mul] at low
  change _ - _ ≤ ∑ x ∈ A.filter p, ∑ y ∈ B, ind (E x y)
  unfold edges
  linarith

private theorem sample (A : Finset α) (B : Finset β) (E : α → β → Prop)
    (m d g : ℝ) (hm : 0 < m) (hd : 0 < d) (hg : 0 < g)
    (hA : (A.card : ℝ) ≤ m) (hB : (B.card : ℝ) ≤ m) (hne : B.Nonempty)
    (hedge : d*m^2 ≤ edges E A B) :
    let bad := fun x z => ((B.filter fun b => E x b ∧ E z b).card : ℝ) < g*m
    ∃ X ⊆ A, d*m/2 ≤ (X.card : ℝ) ∧ d * edges bad X X ≤ 2*g*m*X.card := by
  classical
  let bad (x z : α) := ((B.filter fun b => E x b ∧ E z b).card : ℝ) < g*m
  let N (b : β) := A.filter fun x => E x b
  have deg : d*m^2 ≤ ∑ b ∈ B, ((N b).card : ℝ) := by
    rw [cols] at hedge
    simpa only [sum_ind, N] using hedge
  have badTotal : ∑ b ∈ B, edges bad (N b) (N b) ≤ g*m^3 := by
    dsimp only [N]
    rw [count_common]
    calc
      _ ≤ ∑ _x ∈ A, ∑ _z ∈ A, g*m := by
        apply Finset.sum_le_sum
        intro x hx
        apply Finset.sum_le_sum
        intro z hz
        split_ifs with h
        · exact (show ((B.filter fun b => E x b ∧ E z b).card : ℝ) < g*m from h).le
        · positivity
      _ ≤ g*m^3 := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        have ha : 0 ≤ (A.card : ℝ) := by positivity
        nlinarith [mul_le_mul_of_nonneg_right
          (mul_self_le_mul_self ha hA) (show 0 ≤ g*m by positivity)]
  obtain ⟨b,hb,hs,ht⟩ := select_neighborhood B (fun b => ((N b).card : ℝ))
    (fun b => edges bad (N b) (N b)) m d g hm hd hg hB hne deg badTotal (by
      intro b hb
      unfold edges
      exact Finset.sum_nonneg fun x hx => Finset.sum_nonneg fun z hz => ind_nonneg _)
  exact ⟨N b, Finset.filter_subset .., hs, ht⟩

private theorem markov (X : Finset α) (f : α → ℝ) (t : ℝ)
    (hf : ∀ x ∈ X, 0 ≤ f x) :
    t * ((X.filter fun x => t < f x).card : ℝ) ≤ ∑ x ∈ X, f x := by
  classical
  let V := X.filter fun x => t < f x
  calc
    _ = ∑ _x ∈ V, t := by simp [V,mul_comm]
    _ ≤ ∑ x ∈ V, f x := Finset.sum_le_sum (fun x hx => (Finset.mem_filter.mp hx).2.le)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) (fun x hx _ => hf x hx)

private theorem count_except (X : Finset α) (p q : α → Prop) :
    ((X.filter p).card : ℝ) ≤ ((X.filter fun x => p x ∧ ¬q x).card : ℝ) +
      ((X.filter q).card : ℝ) := by
  classical
  calc
    _ = ∑ x ∈ X, ind (p x) := (sum_ind X p).symm
    _ ≤ ∑ x ∈ X, (ind (p x ∧ ¬q x) + ind (q x)) := by
      apply Finset.sum_le_sum
      intro x hx
      by_cases hp : p x <;> by_cases hq : q x <;> simp [ind,hp,hq]
    _ = _ := by rw [Finset.sum_add_distrib, sum_ind, sum_ind]

/-- Graph-preserving extraction. Here the original density is at least 2d.
Both shores in the conclusion are linked by the indicated actual edges. -/
private theorem dense_pairs_aux (A B C : Finset G) (E : G → G → Prop)
    (m d : ℝ) (hm : 0 < m) (hd : 0 < d)
    (hA : (A.card : ℝ) ≤ m) (hB : (B.card : ℝ) ≤ m)
    (hdense : 2*d*m^2 ≤ edges E A B)
    (hlabel : ∀ x y, E x y → x+y ∈ C) :
    ∃ X ⊆ A, ∃ Y ⊆ B,
      d^2*m^2/8 ≤ edges E X Y ∧
      ((X+Y).card : ℝ) * (d^5*m^2/1024) ≤ (C.card : ℝ)^3 := by
  classical
  let A₀ := A.filter fun x => d*m ≤ ((B.filter (E x)).card : ℝ)
  let g := d^3/128
  have hg : 0 < g := by dsimp [g]; positivity
  have hA₀ : (A₀.card : ℝ) ≤ m := (Nat.cast_le.mpr (Finset.card_filter_le ..)).trans hA
  have he : d*m^2 ≤ edges E A₀ B := by
    have h := prune A B E (d*m) (by positivity)
    change _ ≤ edges E A₀ B at h
    nlinarith [mul_le_mul_of_nonneg_left hA (show 0 ≤ d*m by positivity)]
  have hne : B.Nonempty := by
    by_contra! hb
    simp [Finset.not_nonempty_iff_eq_empty.mp (by simpa using hb) ,edges] at he
    nlinarith [show 0 < d*m^2 by positivity]
  let bad (x z : G) := ((B.filter fun b => E x b ∧ E z b).card : ℝ) < g*m
  obtain ⟨X,hX,hsize,hmass⟩ := sample A₀ B E m d g hm hd hg hA₀ hB hne he
  change d * edges bad X X ≤ _ at hmass
  let n : ℝ := X.card
  have hn : 0 < n := (show 0 < d*m/2 by positivity).trans_le hsize
  change d*m/2 ≤ n at hsize
  have small : edges bad X X ≤ d*n^2/32 := by
    apply le_of_mul_le_mul_left (a := d) _ hd
    change d * edges bad X X ≤ 2*(d^3/128)*m*n at hmass
    nlinarith [mul_le_mul_of_nonneg_right hsize (show 0 ≤ d^2*n by positivity)]
  let f (x : G) : ℝ := (X.filter (bad x)).card
  let X' := X.filter fun x => f x ≤ d*n/8
  let Y := B.filter fun y => d*n/2 ≤ ((X.filter fun z => E z y).card : ℝ)
  have hX' : X' ⊆ X := Finset.filter_subset ..
  have hf : ∑ x ∈ X, f x = edges bad X X := by simp only [edges, sum_ind, f]
  have large : 3*n/4 ≤ (X'.card : ℝ) := by
    have mk := markov X f (d*n/8) (by intro x hx; dsimp [f]; positivity)
    rw [hf] at mk
    have parts := Finset.card_filter_add_card_filter_not (s := X) (fun x => f x ≤ d*n/8)
    simp only [not_le] at parts
    have pp : (X'.card : ℝ) + ((X.filter fun x => d*n/8 < f x).card : ℝ) = n := by
      dsimp only [X',n]
      exact_mod_cast parts
    by_contra! h
    nlinarith [mul_lt_mul_of_pos_left (show n/4 < ((X.filter fun x => d*n/8 < f x).card : ℝ) by linarith)
      (show 0 < d*n/8 by positivity)]
  refine ⟨X',fun x hx => (Finset.mem_filter.mp (hX (hX' hx))).1,Y,Finset.filter_subset ..,?_,?_⟩
  · have hr := retain_edges E X X' B hX' (d*m) (d*n/2) (by positivity)
      (fun x hx => (Finset.mem_filter.mp (hX (hX' hx))).2)
    change _ ≤ edges E X' Y at hr
    nlinarith [mul_le_mul_of_nonneg_right hB (show 0 ≤ d*n/2 by positivity),
      mul_le_mul_of_nonneg_left large (show 0 ≤ d*m by positivity),
      mul_le_mul_of_nonneg_right hsize (show 0 ≤ d*m by positivity)]
  · let t := d^5*m^2/1024
    have walks (x) (hx : x ∈ X') (y) (hy : y ∈ Y) :
        t ≤ (((X ×ˢ B).filter fun q => E x q.2 ∧ E q.1 q.2 ∧ E q.1 y).card : ℝ) := by
      let V := X.filter fun z => E z y ∧ ¬bad x z
      have vx : f x ≤ d*n/8 := (Finset.mem_filter.mp hx).2
      have vy : d*n/2 ≤ ((X.filter fun z => E z y).card : ℝ) := (Finset.mem_filter.mp hy).2
      have exc := count_except X (fun z => E z y) (bad x)
      change _ ≤ (V.card : ℝ) + f x at exc
      have hv : d*n/4 ≤ (V.card : ℝ) := by linarith
      rw [count_walks]
      calc
        t ≤ g*m*V.card := by
          have h₁ := mul_le_mul_of_nonneg_left hv (show 0 ≤ g*m by positivity)
          have h₂ := mul_le_mul_of_nonneg_right hsize (show 0 ≤ g*m*d by positivity)
          dsimp [t,g] at *
          nlinarith
        _ = ∑ _z ∈ V, g*m := by simp [mul_comm]
        _ ≤ ∑ z ∈ V, (if E z y then ((B.filter fun b => E x b ∧ E z b).card : ℝ) else 0) := by
          apply Finset.sum_le_sum
          intro z hz
          obtain ⟨_,hey,hgood⟩ := Finset.mem_filter.mp hz
          rw [if_pos hey]
          exact le_of_not_gt hgood
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
          (fun z hz _ => by split_ifs <;> positivity)
    have hw := sumset_of_walks X B X' Y C E hlabel ⌈t⌉₊
      (fun x hx y hy => Nat.ceil_le.mpr (walks x hx y hy))
    have hw' : ((X'+Y).card : ℝ) * (⌈t⌉₊ : ℝ) ≤ (C.card : ℝ)^3 := by exact_mod_cast hw
    exact (mul_le_mul_of_nonneg_left (Nat.le_ceil t) (by positivity)).trans hw'

omit [AddCommGroup G] in
/-- The edge mass equals the cardinality of the original edge set when
the relation itself is supplied as a finset of ordered pairs. -/
private theorem edges_card (F : Finset (G × G)) (A B : Finset G) :
    edges (fun x y => (x,y) ∈ F) A B = ((F ∩ (A ×ˢ B)).card : ℝ) := by
  unfold edges
  rw [← Finset.sum_product']
  change (∑ q ∈ A ×ˢ B, ind (q ∈ F)) = _
  rw [sum_ind]
  have heq : (A ×ˢ B).filter (fun q => q ∈ F) = F ∩ (A ×ˢ B) := by
    ext q
    simp [and_comm]
  rw [heq]

/-- A dense graph with a small restricted sumset contains an induced graph
which retains many of the original edges and has small unrestricted sumset.
Here 2d is the initial edge density. -/
theorem dense_pairs (A B C : Finset G) (F : Finset (G × G)) (m d : ℝ)
    (hm : 0 < m) (hd : 0 < d) (hA : (A.card : ℝ) ≤ m) (hB : (B.card : ℝ) ≤ m)
    (hF : F ⊆ A ×ˢ B) (hdense : 2*d*m^2 ≤ (F.card : ℝ))
    (hlabel : ∀ q ∈ F, q.1 + q.2 ∈ C) :
    ∃ X ⊆ A, ∃ Y ⊆ B,
      d^2*m^2/8 ≤ ((F ∩ (X ×ˢ Y)).card : ℝ) ∧
      ((X+Y).card : ℝ) * (d^5*m^2/1024) ≤ (C.card : ℝ)^3 := by
  have h := dense_pairs_aux A B C (fun x y => (x,y) ∈ F) m d hm hd hA hB
    (by rwa [edges_card, Finset.inter_eq_left.mpr hF]) (fun x y hxy => hlabel _ hxy)
  simpa only [edges_card] using h

/-- Both doubling bounds hold on the same rectangle as the retained edges. -/
theorem dense_pairs_small_doubling (A B C : Finset G) (F : Finset (G × G)) (m d K : ℝ)
    (hm : 0 < m) (hd : 0 < d) (hA : (A.card : ℝ) ≤ m) (hB : (B.card : ℝ) ≤ m)
    (hC : (C.card : ℝ) ≤ K*m) (hF : F ⊆ A ×ˢ B) (hdense : 2*d*m^2 ≤ (F.card : ℝ))
    (hlabel : ∀ q ∈ F, q.1 + q.2 ∈ C) :
    let L := 1024*K^3/d^5
    let s := d^2/8
    ∃ X ⊆ A, ∃ Y ⊆ B, s*m^2 ≤ ((F ∩ (X ×ˢ Y)).card : ℝ) ∧
      ((X+Y).card : ℝ) ≤ L*m ∧
      ((X+X).card : ℝ) ≤ (L^2/s)*X.card ∧ ((Y+Y).card : ℝ) ≤ (L^2/s)*Y.card := by
  dsimp only
  let L := 1024*K^3/d^5
  let s := d^2/8
  have hs : 0 < s := by dsimp [s]; positivity
  obtain ⟨X,hX,Y,hY,hmass,hcross⟩ := dense_pairs A B C F m d hm hd hA hB hF hdense hlabel
  have mass : s*m^2 ≤ ((F ∩ (X ×ˢ Y)).card : ℝ) := by
    dsimp [s]; linarith
  have bound : ((X+Y).card : ℝ) ≤ L*m := by
    have hcube := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ C.card) hC 3
    apply le_of_mul_le_mul_right (a := d^5*m^2/1024) _ (by positivity)
    calc
      _ ≤ (K*m)^3 := hcross.trans hcube
      _ = L*m*(d^5*m^2/1024) := by dsimp [L]; field_simp
  have hrect : s*m^2 ≤ (X.card : ℝ) * Y.card := by
    apply mass.trans
    exact_mod_cast (Finset.card_le_card (Finset.inter_subset_right) |>.trans_eq (Finset.card_product X Y))
  have squared := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (X+Y).card) bound 2
  have doubling (U V : Finset G) (huv : s*m^2 ≤ (U.card : ℝ)*V.card)
      (huv' : ((U+V).card : ℝ)^2 ≤ (L*m)^2) :
      ((U+U).card : ℝ) ≤ L^2/s*U.card := by
    have hn : (U+U).card*V.card ≤ (U+V).card^2 := by
      simpa only [add_comm V U, pow_two] using Finset.ruzsa_triangle_inequality_add_add_add U V U
    have hr : ((U+U).card : ℝ)*V.card ≤ ((U+V).card : ℝ)^2 := by exact_mod_cast hn
    have hV : (0:ℝ) < V.card := by
      by_contra! h
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : (0:ℝ) ≤ U.card) h,
        show 0 < s*m^2 by positivity]
    apply le_of_mul_le_mul_right (a := (V.card : ℝ)*s) _ (by positivity)
    have left := mul_le_mul_of_nonneg_right (hr.trans huv') hs.le
    have right := mul_le_mul_of_nonneg_left huv (sq_nonneg L)
    field_simp [ne_of_gt hs]
    nlinarith
  exact ⟨X,hX,Y,hY,mass,bound,doubling X Y hrect squared,
    doubling Y X (by simpa only [mul_comm (Y.card : ℝ) (X.card : ℝ)] using hrect)
      (by simpa only [add_comm X Y] using squared)⟩

end DenseCubic

#print axioms DenseCubic.sumset_of_walks
#print axioms DenseCubic.retain_edges
#print axioms DenseCubic.select_neighborhood
#print axioms DenseCubic.dense_pairs

#print axioms DenseCubic.dense_pairs_small_doubling
