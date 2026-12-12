import Diagrams

/-!
# Counting unbalanced faces and the exceptions to the cubic
-/

namespace OrchardRoots.Web
open Motion Finset
open scoped Classical
noncomputable section


def Belongs (A : Finset P) (L : Latin) :=
  ∀ ⦃p q r : P⦄, (p,q,r) ∈ L.T → p ∈ A ∧ q ∈ A ∧ r ∈ A

abbrev Curves := Fin 8 → Curve

def sign (F : Curves) (a : Diagram) (i : Fin 8) : Mark ℝ :=
  mark (F i) (a.point i)

def Drawn (F : Curves) (a : Diagram) :=
  Face (sign F a 0) (sign F a 1) (sign F a 2) (sign F a 3)
    (sign F a 4) (sign F a 5) (sign F a 6) (sign F a 7)

def Sound (F : Curves) (a : Diagram) :=
  balanced (sign F a 0) (sign F a 1) (sign F a 2) (sign F a 3)
    (sign F a 4) (sign F a 5) (sign F a 6) (sign F a 7)

def Signed (F : Curves) (a : Diagram) := ∀ i, meets (F i) (sign F a i)

def reading (F : Curves) (a : Diagram) : Rim :=
  ⟨sign F a 0,sign F a 2,sign F a 6,sign F a 7⟩

def tipOf (F : Curves) (a : Diagram) : Tip :=
  let s := sign F a
  ⟨s 0,s 1,s 2,s 3,s 4,step (s 0) (s 3) (s 6) * step (s 6) (s 5) (s 7),step (s 2) (s 4) (s 7)⟩

variable {A : Finset P} {n k K : ℕ} {L : Latin} {a c : Diagram} {S : Finset Diagram}

lemma Fits.common (u : Fits L a) (v : Fits L c) (e : a.outer = c.outer) :
    a.q = c.q ∧ a.d = c.d ∧ a.b = c.b ∧ a.h = c.h := by
  simp only [Diagram.outer,Prod.mk.injEq] at e
  obtain ⟨x,i,j,t⟩ := e
  exact ⟨L.xz _ _ _ _ (x ▸ i ▸ u.far₀) v.far₀, L.xz _ _ _ _ (x ▸ j ▸ u.far₁) v.far₁,
    L.xz _ _ _ _ (t ▸ i ▸ u.far₂) v.far₂, L.xz _ _ _ _ (t ▸ j ▸ u.far₃) v.far₃⟩

lemma Fits.same_far (u : Fits L a) (v : Fits L c) (e : a.key = c.key) :
    a.w = c.w ∧ a.z = c.z ∧ a.h = c.h := by
  simp only [Diagram.key,Prod.mk.injEq] at e
  obtain ⟨w,z,x⟩ := e
  exact ⟨w,z,L.xz _ _ _ _ (z ▸ w ▸ u.near₃) v.near₃⟩

lemma bad_rim {F : Curves} (u : Fits L a) (v : Fits L c) (e : a.outer = c.outer)
    (o : Signed F a) (f : Drawn F a) (bad : ¬Sound F a) :
    reading F a ∈ failures (F 0) (F 2) (F 6) (F 7)
      (sign F c 1) (sign F c 3) (sign F c 4) (sign F c 5) := by
  obtain ⟨q,d,b,h⟩ := u.common v e
  have q' : sign F c 1 = sign F a 1 := congrArg (mark (F 1)) q.symm
  have d' : sign F c 3 = sign F a 3 := congrArg (mark (F 3)) d.symm
  have b' : sign F c 4 = sign F a 4 := congrArg (mark (F 4)) b.symm
  have h' : sign F c 5 = sign F a 5 := congrArg (mark (F 5)) h.symm
  rw [q',d',b',h']
  exact ⟨f,o 0,o 2,o 6,o 7,bad⟩

lemma good_tip {F : Curves} (u : Fits L a) (v : Fits L c) (e : a.key = c.key)
    (o : Signed F a) (f : Drawn F a) (t : Sound F a) :
    tipOf F a ∈ tips (F 0) (F 1) (F 2) (F 3) (F 4) (sign F c 6) (sign F c 7)
      (step (sign F c 6) (sign F c 5) (sign F c 7)) 1 := by
  obtain ⟨w,z,h⟩ := u.same_far v e
  have w' : sign F c 6 = sign F a 6 := congrArg (mark (F 6)) w.symm
  have z' : sign F c 7 = sign F a 7 := congrArg (mark (F 7)) z.symm
  have h' : sign F c 5 = sign F a 5 := congrArg (mark (F 5)) h.symm
  rw [w',z',h']
  exact ⟨Face.tip f t,o 0,o 1,o 2,o 3,o 4⟩

lemma key_size (inA : Belongs A L) (le : A.card ≤ n) (g : ∀ a ∈ S, Fits L a) :
    (S.image Diagram.key).card ≤ n^3 := by
  have sub : S.image Diagram.key ⊆ A ×ˢ (A ×ˢ A) := by
    intro _ h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    have u := g a ha
    exact mem_product.mpr ⟨(inA u.near₁).2.2,mem_product.mpr ⟨(inA u.near₂).1,(inA u.far₀).1⟩⟩
  refine (card_le_card sub).trans ?_
  rw [card_product,card_product,show n^3 = n*(n*n) by ring]
  exact Nat.mul_le_mul le (Nat.mul_le_mul le le)

lemma outer_size (inA : Belongs A L) (le : A.card ≤ n) (g : ∀ a ∈ S, Fits L a) :
    (S.image Diagram.outer).card ≤ n^4 := by
  have sub : S.image Diagram.outer ⊆ A ×ˢ (A ×ˢ (A ×ˢ A)) := by
    intro _ h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    have u := g a ha
    exact mem_product.mpr ⟨(inA u.far₀).1,mem_product.mpr ⟨(inA u.far₀).2.2,
      mem_product.mpr ⟨(inA u.far₁).2.2,(inA u.far₂).1⟩⟩⟩
  refine (card_le_card sub).trans ?_
  rw [card_product,card_product,card_product,show n^4 = n*(n*(n*n)) by ring]
  exact Nat.mul_le_mul le (Nat.mul_le_mul le (Nat.mul_le_mul le le))

theorem count_bad (D : ℕ) : ∃ m : ℕ, ∀ {L : Latin} {A : Finset P} {n k : ℕ} {F : Curves}
    {S : Finset Diagram}, Belongs A L → A.card ≤ n → Capped A k →
    (∀ i, (F i).totalDegree ≤ D) → (∀ a ∈ S, Fits L a) →
    (∀ a ∈ S, Signed F a) → (∀ a ∈ S, Drawn F a) →
    (∀ a ∈ S, ¬Sound F a) → S.card ≤ n^4 * (m*k) := by
  obtain ⟨m,lim⟩ := few_failures D
  refine ⟨m,?_⟩
  intro L A n k F S inA le cap size g ok f bad
  apply count_groups Diagram.outer _ _ (outer_size inA le g)
  intro c hc T ts same
  obtain ⟨B,bl,h⟩ := lim (F 0) (F 2) (F 6) (F 7) (size 0) (size 2) (size 6) (size 7)
    (sign F c 1) (sign F c 3) (sign F c 4) (sign F c 5)
  have e (a) (ha : a ∈ T) : a.p.1 ∈ B :=
    h _ (bad_rim (g _ (ts ha)) (g _ hc) (same _ ha)
      (ok _ (ts ha)) (f _ (ts ha)) (bad _ (ts ha)))
  refine (group_bound (fun a => a.p.1) B (c := k) e ?_).trans (Nat.mul_le_mul_right _ bl)
  intro x _ U ut fixed
  refine (card_le_card_of_injOn Diagram.p (t := A.filter fun p => p.1 = x) ?_ ?_).trans
    (Spatial.vertical_bound cap _)
  · exact fun _ ha => mem_filter.mpr ⟨(inA (g _ (ts (ut ha))).near₀).1,fixed _ ha⟩
  intro a ha b hb eq
  exact (g _ (ts (ut ha))).by_outer (g _ (ts (ut hb)))
    ((same _ (ut ha)).trans (same _ (ut hb)).symm) eq

end
end OrchardRoots.Web

#print axioms OrchardRoots.Web.count_bad
