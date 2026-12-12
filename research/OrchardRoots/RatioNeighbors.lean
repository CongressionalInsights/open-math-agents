import AtRest

/-!
# Each reference endpoint has few others with a repeated ratio on many columns
-/

namespace OrchardRoots.Fixed
open Finset Motion MvPolynomial
open scoped Classical
noncomputable section

variable {A : Finset P} {E U : Finset (P × P)} {k n C R H : ℕ}
  {x z a : P} {s : P → P → ℝ} {u v g h : P → P}
def matchesAt (A : Finset P) (E : Finset (P × P)) (s : P → P → ℝ)
    (x a : P) (t : ℝ) :=
  A.filter fun z => (x,z) ∈ E ∧ (a,z) ∈ E ∧ s x z = t*s a z

def follows (A : Finset P) (E : Finset (P × P)) (s : P → P → ℝ)
    (n R : ℕ) (x a : P) : Prop :=
  ∃ t : ℝ, t ≠ 0 ∧ n ≤ R*(matchesAt A E s x a t).card

lemma follows.flip (p : follows A E s n R x a) : follows A E s n R a x := by
  obtain ⟨t,nt,q⟩ := p
  refine ⟨t⁻¹,inv_ne_zero nt,q.trans (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
  intro z h
  obtain ⟨i,b,c,d⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨i,c,b,by rw [d,inv_mul_cancel_left₀ nt]⟩

lemma shared_cost (d : Chords A E s) (a : P) :
    ∃ f t : P → ℝ, (∀ x ∈ A, f x ≠ 0) ∧ (∀ z ∈ A, t z ≠ 0) ∧
      n*(A.filter fun x => follows A E s n R x a).card ≤ R*(Spatial.agreements A f t).card := by
  let B := A.filter fun x => follows A E s n R x a
  have choice (x) : ∃ c : ℝ, c ≠ 0 ∧
      (x ∈ B → n ≤ R*(matchesAt A E s x a c).card) := by
    by_cases e : x ∈ B
    · obtain ⟨t,q,g⟩ := (mem_filter.mp e).2
      exact ⟨t,q,fun _ => g⟩
    exact ⟨1,one_ne_zero,fun h => (e h).elim⟩
  choose f nf big using choice
  let t (z) := (s a z)⁻¹
  let W := Spatial.agreements A f t
  have hn (x) (hx : x ∈ A) :
      (if x ∈ B then n else 0) ≤ R*(W.filter fun u => u.1 = x).card := by
    split
    · rename_i h
      refine (big x h).trans (Nat.mul_le_mul_left _ ?_)
      apply card_le_card_of_injOn (fun z => (x,z))
      · intro z hz
        obtain ⟨b,e,_,r⟩ := mem_filter.mp hz
        obtain ⟨y,m,v⟩ := d.marked _ _ e
        refine mem_filter.mpr ⟨mem_filter.mpr
          ⟨mem_product.mpr ⟨hx,b⟩,d.distinct _ _ e,y,m,?_⟩,rfl⟩
        change f x • (x-y) = (s a z)⁻¹ • (z-y)
        rw [←v,r,mul_comm,mul_smul,inv_smul_smul₀ (d.nz a z)]
      exact fun _ _ _ _ e => (Prod.mk.inj e).2
    exact Nat.zero_le _
  refine ⟨f,t,fun x _ => nf x,fun z _ => inv_ne_zero (d.nz a z),?_⟩
  have h := sum_le_sum hn
  have map : Set.MapsTo (fun u : P × P => u.1) (↑W) (↑A) := by
    intro u he
    have m : u ∈ A ×ˢ A := (mem_filter.mp he).1
    exact (mem_product.mp m).1
  rw [←sum_filter,sum_const,smul_eq_mul,←mul_sum,←card_eq_sum_card_fiberwise map] at h
  have e : A.filter (fun x => x ∈ B) = B := filter_mem_eq_inter.trans (inter_eq_right.mpr
    (filter_subset ..))
  rw [e,mul_comm B.card] at h
  exact h

def Uncrowded (A : Finset P) (E : Finset (P × P)) (s : P → P → ℝ) (n R H : ℕ) :=
  ∀ a, H*(A.filter fun x => follows A E s n R x a).card < n

theorem uncrowded (k R H : ℕ) (hk : 0 < k) (rp : 0 < R) (hp : 0 < H) :
    ∃ N : ℕ, ∀ {A : Finset P} {E : Finset (P × P)} {s : P → P → ℝ} {n : ℕ},
      N ≤ n → A.card ≤ n → Capped A k → Chords A E s → Uncrowded A E s n R H := by
  obtain ⟨N,few⟩ := Spatial.agreement_sparse k (H*R) hk (by positivity)
  refine ⟨N,?_⟩
  intro A E s n size an cap d a
  obtain ⟨f,t,nf,nt,b⟩ := shared_cost (n := n) (R := R) d a
  have h := (Nat.mul_le_mul_left H b).trans_lt (by
    rw [←mul_assoc H R];exact few n size A an cap f t nf nt)
  rw [mul_left_comm H n,sq] at h
  exact Nat.lt_of_mul_lt_mul_left h

end
end OrchardRoots.Fixed

#print axioms OrchardRoots.Fixed.uncrowded
