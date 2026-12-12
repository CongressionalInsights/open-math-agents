import SquareCover
import DenseRows
import DirectionBound

/-!
# The cost of the exceptional records

Each possible abscissa accounts for at most k sample points.
Schwartz-Zippel bounds the exceptional pairs of abscissae.
-/

namespace OrchardRoots.Web
open Motion Finset
open scoped Classical
noncomputable section

variable {I X : Type} {S : Finset I} {A : Finset P} {n k m K : ℕ}

lemma group_bound (f : I → X) (T : Finset X) {c : ℕ}
    (h : ∀ a ∈ S, f a ∈ T)
    (one : ∀ b ∈ T, ∀ U ⊆ S, (∀ a ∈ U, f a = b) → U.card ≤ c) : S.card ≤ T.card*c := by
  rw [card_eq_sum_card_fiberwise (f := f) (t := T) (show Set.MapsTo f (↑S) (↑T) from fun _ => h _)]
  refine (sum_le_sum (s := T) (g := fun _ => c) fun b hb =>
    one b hb _ (filter_subset ..) fun _ ha => (mem_filter.mp ha).2).trans_eq ?_
  rw [sum_const,smul_eq_mul]

lemma count_groups [DecidableEq X] (f : I → X) (a c : ℕ) (h : (S.image f).card ≤ a)
    (one : ∀ b ∈ S, ∀ U ⊆ S, (∀ i ∈ U, f i = f b) → U.card ≤ c) : S.card ≤ a*c := by
  refine (group_bound f (S.image f) (c := c) (fun _ hi => mem_image_of_mem _ hi) ?_).trans
    (Nat.mul_le_mul_right c h)
  intro y hy
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  exact one b hb

lemma two_cases (f : I → Prop) (a b : ℕ)
    (pos : ∀ T ⊆ S, (∀ i ∈ T, f i) → T.card ≤ a)
    (neg : ∀ T ⊆ S, (∀ i ∈ T, ¬ f i) → T.card ≤ b) : S.card ≤ a+b := by
  rw [← card_filter_add_card_filter_not (s := S) f]
  exact Nat.add_le_add (pos _ (filter_subset ..) fun _ h => (mem_filter.mp h).2)
    (neg _ (filter_subset ..) fun _ h => (mem_filter.mp h).2)

def scalarGrid (S : Finset ℝ) (F : Curve) :=
  (Fintype.piFinset fun _ : Fin 2 => S).filter fun p => MvPolynomial.eval p F = 0

lemma grid_bound (S : Finset ℝ) {F : Curve} (nf : F ≠ 0) :
    (scalarGrid S F).card ≤ F.totalDegree*S.card := by
  rcases S.eq_empty_or_nonempty with h|h
  · subst S
    apply le_trans (card_filter_le ..)
    simp
  have hn := card_pos.mpr h
  have g := MvPolynomial.schwartz_zippel_totalDegree nf S
  have x := (div_le_div_iff₀ (by positivity) (by positivity)).mp g
  have y : (scalarGrid S F).card * S.card ≤ F.totalDegree * S.card^2 := by
    unfold scalarGrid
    exact_mod_cast x
  apply le_of_mul_le_mul_right _ hn
  exact y.trans_eq (by ring)

def gridPairs (A : Finset P) (F : Curve) :=
  (A ×ˢ A).filter fun e => value F (e.1.1,e.2.1) = 0

lemma grid_count (cap : Capped A k) (an : A.card ≤ n) {F : Curve}
    (nf : F ≠ 0) (df : F.totalDegree ≤ m) :
    (gridPairs A F).card ≤ m*n*k^2 := by
  let D := A.image Prod.fst
  let f := fun t : P × P => atPt (t.1.1,t.2.1)
  have len : (scalarGrid D F).card ≤ m*n :=
    (grid_bound D nf).trans (Nat.mul_le_mul df (card_image_le.trans an))
  refine (group_bound f (scalarGrid D F) (c := k^2) ?_ ?_).trans (Nat.mul_le_mul_right _ len)
  · intro t ht
    obtain ⟨g,h⟩ := mem_filter.mp ht
    obtain ⟨a,b⟩ := mem_product.mp g
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,h⟩
    intro i
    fin_cases i
    · exact mem_image.mpr ⟨t.1,a,rfl⟩
    exact mem_image.mpr ⟨t.2,b,rfl⟩
  intro u _ T sub same
  let V (x : ℝ) := A.filter fun p => p.1 = x
  have incl : T ⊆ V (u 0) ×ˢ V (u 1) := by
    intro t ht
    obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp (sub ht)).1
    rw [← same t ht]
    exact mem_product.mpr ⟨mem_filter.mpr ⟨a,rfl⟩,mem_filter.mpr ⟨b,rfl⟩⟩
  apply (card_le_card incl).trans
  rw [card_product,sq]
  exact Nat.mul_le_mul (Spatial.vertical_bound cap _) (Spatial.vertical_bound cap _)

lemma cubic_cost (A : Finset P) (an : A.card ≤ n) (av : avoids A n K 3)
    (B : Finset Curve) (bl : B.card ≤ m) (good : ∀ G ∈ B, G ≠ 0 ∧ G.totalDegree ≤ 3) :
    K * ((B.biUnion fun G => A.filter fun p => value G p = 0) ×ˢ A).card ≤ m*n^2 := by
  rw [card_product,← mul_assoc,sq,← mul_assoc]
  apply Nat.mul_le_mul _ an
  refine (Nat.mul_le_mul_left K card_biUnion_le).trans ?_
  rw [mul_sum]
  refine (sum_le_sum (g := fun _ => n)
    (fun i hi => av i (good i hi).1 (good i hi).2)).trans ?_
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ bl

theorem Cover.count {J : Type} {S : Finset J} {T : Set I}
    {p r : I → P} (h : Cover m T p r)
    (cap : Capped A k) (an : A.card ≤ n) (av : avoids A n K 3)
    (f : J → I) (sub : ∀ a ∈ S, f a ∈ T)
    (mem : ∀ a ∈ S, p (f a) ∈ A ∧ r (f a) ∈ A)
    (inj : Set.InjOn (fun a => (p (f a),r (f a))) (↑S)) :
    K*S.card ≤ K*(m*n*k^2)+m*n^2 := by
  obtain ⟨F,nf,df,B,bl,good,cover⟩ := h
  let U := (B.biUnion fun G => A.filter fun p => value G p = 0) ×ˢ A
  have maps : Set.MapsTo (fun a => (p (f a),r (f a))) (↑S) (↑(gridPairs A F ∪ U)) := by
    intro a ha
    obtain ⟨x,y⟩ := mem a ha
    apply mem_union.mpr
    rcases cover _ (sub a ha) with e|⟨G,hg,e⟩
    · exact .inl (mem_filter.mpr ⟨mem_product.mpr ⟨x,y⟩,e⟩)
    exact .inr (mem_product.mpr ⟨mem_biUnion.mpr ⟨G,hg,mem_filter.mpr ⟨x,e⟩⟩,y⟩)
  have b := (card_le_card_of_injOn _ maps inj).trans (card_union_le ..)
  refine (Nat.mul_le_mul_left _ b).trans ?_
  rw [mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (grid_count cap an nf df))
    (cubic_cost A an av B bl good)
end
end OrchardRoots.Web

#print axioms OrchardRoots.Web.Cover.count
