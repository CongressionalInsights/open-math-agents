import Mathlib

namespace PairFibers

abbrev Eval := ℝ × ℝ

def det (p q : Eval) := p.1*q.2 - p.2*q.1
def vanishes (c p : Eval) := c.1*p.1 + c.2*p.2 = 0

/-- The two-mark minor test is precisely existence of a nonzero pencil member
through both marks, including base marks. -/
theorem same_member (p q : Eval) :
    det p q = 0 ↔ ∃ c : Eval, c ≠ 0 ∧ vanishes c p ∧ vanishes c q := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨x,y⟩
  change a*y-b*x=0 ↔ ∃ c : Eval, c ≠ 0 ∧ c.1*a+c.2*b=0 ∧ c.1*x+c.2*y=0
  constructor
  · intro h
    by_cases hb : b=0
    · by_cases ha : a=0
      · by_cases hx : x=0
        · exact ⟨(1,0), fun e => one_ne_zero (congrArg Prod.fst e), by simp [ha,hb], by simp [hx]⟩
        · exact ⟨(y,-x), fun e => hx (by simpa using congrArg Prod.snd e), by simp [ha,hb], by dsimp; ring⟩
      · have hy : y=0 := (mul_eq_zero.mp (by simpa [hb] using h)).resolve_left ha
        exact ⟨(0,1), fun e => one_ne_zero (congrArg Prod.snd e), by simp [hb], by simp [hy]⟩
    · exact ⟨(b,-a), fun e => hb (congrArg Prod.fst e), by dsimp; ring, by dsimp; linarith⟩
  · rintro ⟨⟨u,v⟩, hne, hp, hq⟩
    change u*a+v*b=0 at hp
    change u*x+v*y=0 at hq
    by_cases hu : u=0
    · have hv : v ≠ 0 := fun h => hne (by ext <;> simp [hu,h])
      have hb := (mul_eq_zero.mp (by simpa [hu] using hp : v*b=0)).resolve_left hv
      have hy := (mul_eq_zero.mp (by simpa [hu] using hq : v*y=0)).resolve_left hv
      simp [hb,hy]
    · have he : u*(a*y-b*x)=0 := by linear_combination y*hp - b*hq
      exact (mul_eq_zero.mp he).resolve_left hu

/-- Away from a grid's base points, zero minor is transitive. -/
theorem same_fiber {p q r : Eval} (hq : q ≠ 0) (h1 : det p q=0) (h2 : det q r=0) :
    det p r=0 := by
  unfold det at *
  by_cases hx : q.1=0
  · have hy : q.2 ≠ 0 := fun h => hq (Prod.ext hx h)
    have he : q.2*(p.1*r.2-p.2*r.1)=0 := by linear_combination r.2*h1+p.2*h2
    exact (mul_eq_zero.mp he).resolve_left hy
  · have he : q.1*(p.1*r.2-p.2*r.1)=0 := by linear_combination r.1*h1+p.1*h2
    exact (mul_eq_zero.mp he).resolve_left hx

/-- Small fibers cost linearly in their total mark budget. Counts are ordered. -/
theorem bounded_fiber_budget {ι : Type*} (I : Finset ι) (w : ι → ℕ) (b : ℕ)
    (hw : ∀ i ∈ I, w i ≤ b+1) :
    ∑ i ∈ I, w i*(w i-1) ≤ b*∑ i ∈ I, w i := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [Nat.mul_comm (w i)]
  exact Nat.mul_le_mul_right _ (by have := hw i hi; omega)

/-- Orient each rejected pair with an exceptional mark first. A bound on
the exceptional part of each occupied class gives a linear total charge. -/
theorem exception_pairs {V I : Type*} [DecidableEq V] [DecidableEq I]
    (P : Finset V) (E : Finset (V × V)) (f : V → I) (bad : Finset V) (b : ℕ)
    (he : ∀ e ∈ E, e.1 ∈ P ∧ e.2 ∈ P ∧ f e.1 = f e.2 ∧ e.1 ∈ bad)
    (hw : ∀ q ∈ P, (P.filter (fun p => f p = f q ∧ p ∈ bad)).card ≤ b) :
    E.card ≤ P.card*b := by
  let part := fun q => (P.filter (fun p => f p = f q ∧ p ∈ bad)) ×ˢ ({q} : Finset V)
  have hsub : E ⊆ P.biUnion part := by
    intro e h
    obtain ⟨hp,hq,hf,hb⟩ := he e h
    apply Finset.mem_biUnion.mpr
    exact ⟨e.2,hq,Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hp,hf,hb⟩,by simp⟩⟩
  calc E.card ≤ (P.biUnion part).card := Finset.card_le_card hsub
       _ ≤ ∑ q ∈ P, (part q).card := Finset.card_biUnion_le
       _ ≤ ∑ _q ∈ P, b := Finset.sum_le_sum fun q h => by simpa [part] using hw q h
       _ = P.card*b := by simp

theorem four_anchor_votes (v : Fin 4 → Fin 3) : ∃ a b, a ≠ b ∧ v a = v b := by
  by_contra! h
  have hinj : Function.Injective v := fun _ _ he => by_contra fun hn => h _ _ hn he
  have hc := Fintype.card_le_of_injective v hinj
  simp at hc

#print axioms same_member
#print axioms same_fiber
#print axioms bounded_fiber_budget
#print axioms exception_pairs
#print axioms four_anchor_votes
end PairFibers
