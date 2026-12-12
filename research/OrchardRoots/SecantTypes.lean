import DualCuts

/-!
# Counting ordered secants in a pencil

At most one endpoint of a nonvertical segment is exceptional for a
given pencil. From the other endpoint one can recover its secant line.
-/
namespace OrchardRoots.Spatial
open Finset Homot
open scoped Classical
noncomputable section

def chords (D Z : Finset Plane) :=
  (D ×ˢ D).filter fun de => de.1.1 ≠ de.2.1 ∧ sec de.1 de.2 ∈ Z

def readLine (a b c : ℝ) (d : Plane) :=
  let m := (c-b*d.2)/(a-b*d.1)
  (m,d.2-m*d.1)

lemma recover_line {a b c : ℝ} {z d : Plane} (h : Through z d)
    (m : a*z.1+b*z.2=c) (ne : a-b*d.1 ≠ 0) : readLine a b c d = z := by
  unfold Through at h
  have eq : (c-b*d.2)/(a-b*d.1) = z.1 := by
    apply (div_eq_iff ne).mpr
    linear_combination -m - b*h
  unfold readLine
  dsimp
  rw [eq]
  exact Prod.ext rfl (by dsimp; linarith)

lemma chords_bound {D Q : Finset Plane} {k : ℕ} (cap : Capped D k)
    {a b : ℝ} (ab : a ≠ 0 ∨ b ≠ 0) (c : ℝ) :
    (chords D (cut Q a b c)).card ≤ 2*D.card*k := by
  let atD := fun d => D.filter fun e => Through (readLine a b c d) e
  let B := fun d : Plane => (atD d).image fun e => (d,e)
  let T := D.biUnion B
  have sz : T.card ≤ D.card*k := by
    refine card_biUnion_le.trans ?_
    have localBound (d : Plane) (_ : d ∈ D) : (B d).card ≤ k := by
      refine card_image_le.trans (cap (atD d) (filter_subset ..) _ _
        (through_line (z := readLine a b c d) ?_))
      exact fun _ h => (mem_filter.mp h).2
    simpa only [sum_const,Nat.nsmul_eq_mul] using sum_le_sum localBound
  have member {d e z : Plane} (hd : d ∈ D) (he : e ∈ D)
      (p : Through z d) (q : Through z e) (m : a*z.1+b*z.2=c)
      (ne : a-b*d.1 ≠ 0) : (d,e) ∈ T := by
    refine mem_biUnion.mpr ⟨d,hd,mem_image.mpr ⟨e,mem_filter.mpr ⟨he,?_⟩,rfl⟩⟩
    rwa [recover_line p m ne]
  have inc : chords D (cut Q a b c) ⊆ T ∪ T.image Prod.swap := by
    rintro ⟨d,e⟩ h
    obtain ⟨hm,nz,inZ⟩ := mem_filter.mp h
    obtain ⟨hd,he⟩ := mem_product.mp hm
    have nz' : d.1 ≠ e.1 := nz
    have m := (mem_filter.mp inZ).2
    by_cases t : a-b*d.1 = 0
    · have ne : a-b*e.1 ≠ 0 := by
        intro u
        have bn : b ≠ 0 := by
          intro h
          have an := ab.resolve_right (by simp [h])
          exact an (by rw [h] at t; linarith)
        exact nz' (mul_left_cancel₀ bn (by linarith))
      exact mem_union_right _ (mem_image.mpr ⟨(e,d),
        member he hd (second nz') (first ..) m ne,rfl⟩)
    · exact mem_union_left _ (member hd he (first ..) (second nz') m t)
  exact (card_le_card inc).trans (((card_union_le ..).trans
    (Nat.add_le_add sz (card_image_le.trans sz))).trans_eq (by ring))

abbrev Key := Finset Plane × Plane × Plane

def codes (D : Finset Plane) (U : Finset (Finset Plane)) : Finset Key :=
  U.biUnion fun Z => (chords D Z).image fun x => (Z,x)

lemma codes_bound {D : Finset Plane} {k : ℕ} (cap : Capped D k)
    {U : Finset (Finset Plane)}
    (pencils : ∀ Z ∈ U, ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ Z = cut (secants D) a b c) :
    (codes D U).card ≤ U.card*(2*D.card*k) := by
  refine card_biUnion_le.trans ?_
  have sizes (Z : Finset Plane) (hz : Z ∈ U) :
      ((chords D Z).image fun x => (Z,x)).card ≤ 2*D.card*k := by
    obtain ⟨_,_,c,ab,rfl⟩ := pencils Z hz
    exact card_image_le.trans (chords_bound cap ab c)
  simpa only [sum_const,Nat.nsmul_eq_mul] using sum_le_sum sizes

lemma has_normal {p q : Space} {D : Finset Plane} (pq : p ≠ q)
    (ne : (pencil D p q).Nonempty) : p.2.1-q.2.1 ≠ 0 ∨ p.1-q.1 ≠ 0 := by
  by_contra! eq
  obtain ⟨r,s⟩ := eq
  obtain ⟨z,hz⟩ := ne
  have c : (p.2.1-q.2.1)*z.1+(p.1-q.1)*z.2=p.2.2-q.2.2 :=
    (mem_filter.mp hz).2
  exact pq (Prod.ext (sub_eq_zero.mp s) (Prod.ext (sub_eq_zero.mp r)
    (by rw [r,s] at c; linarith)))

theorem available_codes (st : SecantBound) (k B : ℕ) (hk : 0 < k) (hb : 0 < B) :
    ∃ M : ℕ, 0 < M ∧ ∀ n ≥ 2*B, ∀ D : Finset Plane, D.card ≤ n → Capped D k →
      ∃ U : Finset Key, U.card ≤ M*n^2 ∧
        ∀ (p q : Space), p ≠ q → n ≤ B*(pencil D p q).card →
          ∀ d ∈ D, ∀ e ∈ D, d.1 ≠ e.1 → sec d e ∈ pencil D p q →
            (pencil D p q,d,e) ∈ U := by
  obtain ⟨L,hL,thm⟩ := st B hb
  refine ⟨L*2*k,by positivity,?_⟩
  intro n hn D dn cap
  have qn : (secants D).card ≤ n^2 :=
    card_image_le.trans (by rw [card_product,sq]; exact Nat.mul_le_mul dn dn)
  obtain ⟨Z,sz,cov⟩ := thm n hn (secants D) qn
  let U := Z.filter fun u => ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ u = cut (secants D) a b c
  refine ⟨codes D U,?_,?_⟩
  · refine (codes_bound cap (U := U) (fun _ h => (mem_filter.mp h).2)).trans ?_
    have su : U.card ≤ L*n := (card_filter_le ..).trans sz
    exact (Nat.mul_le_mul su (Nat.mul_le_mul_right k (Nat.mul_le_mul_left 2 dn))).trans_eq
      (by ring)
  intro p q pq big d hd e he ne h
  have m := has_normal pq (show (pencil D p q).Nonempty from ⟨_,h⟩)
  refine mem_biUnion.mpr ⟨pencil D p q,mem_filter.mpr ⟨cov _ _ _ m big,
    ⟨_,_,_,m,rfl⟩⟩,mem_image.mpr ⟨(d,e),mem_filter.mpr
    ⟨mem_product.mpr ⟨hd,he⟩,ne,h⟩,rfl⟩⟩

end
end OrchardRoots.Spatial
