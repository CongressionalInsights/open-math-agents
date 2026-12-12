import ZoneSample

/-!
# A two-sided window at the very same marked pivot
-/

namespace OrchardRoots.Window
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep
open History (Partition Trio Marked Key zone past)

variable {S B W : Finset ℝ²} {T U V A : Finset Line} {C m R K : ℕ}
  {x y z : Line → ℝ²} {v : Line → ℝ} {h : ℝ} {l k : Line}

open History (Ordered position position_inj position_lt)

def near (T : Finset Line) (v : Line → ℝ) (m : ℕ) (y : Line → ℝ²) (l : Line) :=
  T.filter fun j => y j = y l ∧ (j ∈ past T v m (y l) l ∨ l ∈ past T v m (y l) j)

lemma near_size (p : Trio S T y x z) (o : Ordered S T h v) (e : l ∈ T) (m : ℕ) :
    (near T v m y l).card ≤ 2*m := by
  let a := position T v (y l) (v l)
  refine le_trans (b := (Ico (a-m) (a+m)).card) ?_ (by rw [Nat.card_Ico];omega)
  apply card_le_card_of_injOn (fun j => position T v (y l) (v j))
  · intro j hj
    obtain ⟨d,b,c⟩ := mem_filter.mp hj
    apply mem_Ico.mpr
    rcases c with c|c
    · obtain ⟨q,s,t,u⟩ := mem_filter.mp c
      exact ⟨Nat.sub_le_iff_le_add.mpr u.le,(position_lt q s t).trans_le (Nat.le_add_right ..)⟩
    obtain ⟨q,s,t,u⟩ := mem_filter.mp c
    exact ⟨(Nat.sub_le ..).trans (position_lt q s t).le,u⟩
  intro j hj k hk u
  obtain ⟨a,d,_⟩ := mem_filter.mp hj
  obtain ⟨b,f,_⟩ := mem_filter.mp hk
  exact position_inj o p.sub (p.pivot _ e).1 a (d ▸ (p.pivot _ a).2)
    b (f ▸ (p.pivot _ b).2) u

lemma near_other (e : k ∈ near T v m y l) : k ≠ l := by
  rintro rfl
  rcases (mem_filter.mp e).2.2 with a|a <;> exact lt_irrefl _ (mem_filter.mp a).2.2.1

lemma class_near (p : Trio S T y x z) (o : Ordered S T h v)
    (g : Partition S T v m y) (e : l ∈ T) (j : k ∈ T)
    (eq : g.key l = g.key k) (ne : k ≠ l) :
    k ∈ near T v m y l := by
  have same : y k = y l := single_class g (Subset.refl T) eq.symm j e
  refine mem_filter.mpr ⟨j,same,?_⟩
  rcases lt_trichotomy (v k) (v l) with a|a|a
  · exact Or.inl (g.close _ e _ j eq a)
  · exact (ne (o.unique p.sub (p.pivot _ e).1 j (same ▸ (p.pivot _ j).2)
      e (p.pivot _ e).2 a)).elim
  exact Or.inr (same ▸ g.close _ j _ e eq.symm a)

end
end OrchardRoots.Window

#print axioms OrchardRoots.Window.near_size
#print axioms OrchardRoots.Window.class_near
