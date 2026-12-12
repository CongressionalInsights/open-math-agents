import ConicTests
import DenseRatio
import CollectFace

/-!
# Common columns giving independent conic tests on each row
-/

namespace OrchardRoots.Web
open Motion Finset
open scoped Classical
noncomputable section

variable {I ι : Type} {A : Finset P} {S : Finset I} {x z : I → ι → P} {y : I → P}
  {s : I → ι → ℝ} {K n r : ℕ}

def price (K : ℕ) : ℕ → ℕ
  | 0 => K
  | r+1 => (2*price K r)^2

lemma price_pos (r : ℕ) (kp : 0 < K) : 0 < price K r := by
  induction r with
  | zero => exact kp
  | succ r ih => rw [price]; positivity

lemma price_up (K r : ℕ) : price K r ≤ price K (r+1) := by
  rw [price]
  nlinarith [Nat.le_mul_self (2*price K r)]

def Frame (G : Curve) (b : Fin r → ι → P) (w : ι → P) (Y : Fin r → P) :=
  ∀ j, Regular G (Y j) ∧ ∃ t, Cell w (b j) (Y j) t

lemma cut_rows (o : Table A S x z y s) (i : ι) (an : A.card ≤ n) (hn : 0 < n)
    (dense : n^2 ≤ K*S.card) (av : avoids A n (2*K) 3) (Y : (ι → P) → Fin r → P) :
    ∃ b : ι → P, ∃ p : (ι → P) → P, ∃ T ⊆ S, n^2 ≤ (2*K)^2*T.card ∧
      ∀ a ∈ T, (∃ c ∈ S, x c = x a ∧ z c = b ∧ y c = p (x a)) ∧
        (restDim (push (p (x a)) (Y (x a))) = 0 ∨
        restDim (push (p (x a)) (Y (x a))) < restDim (Y (x a))) := by
  choose F nf fd cut using fun w => test_conic (Y w)
  let keep := fun a => value (F (x a)) (y a) ≠ 0
  let R := S.filter keep
  have rs : R ⊆ S := filter_subset ..
  have many : n^2 ≤ 2*K*R.card := by
    apply survive x keep ((o.xn i).trans an) dense
    intro w _
    refine av.few le_rfl _ (nf w) ((fd w).trans (by decide)) y
      ((section_inj o w).mono (coe_subset.mpr (filter_subset ..)))
      (fun a ha => o.my a (row_mem.mp (mem_filter.mp ha).1).1) ?_
    intro a ha
    obtain ⟨h,e⟩ := mem_filter.mp ha
    rw [← (row_mem.mp h).2]
    exact not_not.mp e
  obtain ⟨b,_,T,tr,dt,hb⟩ := many_neighbors x z (dense_nonempty hn many)
    (((o.sub rs).xn i).trans an) (((o.sub rs).zn i).trans an) (o.sub rs).pair
  have get (w : ι → P) (h : ∃ a ∈ T, x a = w) :
      ∃ p : P, ∃ c ∈ R, x c = w ∧ z c = b ∧ y c = p := by
    obtain ⟨a,ha,rfl⟩ := h
    obtain ⟨c,hc,xc,zc⟩ := hb a ha
    exact ⟨y c,c,hc,xc,zc,rfl⟩
  choose! p hp using get
  refine ⟨b,p,T,tr.trans rs,kept_size hn many dt,?_⟩
  intro a ha
  obtain ⟨c,hc,xc,zc,yc⟩ := hp (x a) ⟨a,ha,rfl⟩
  refine ⟨⟨c,rs hc,xc,zc,yc⟩,cut _ _ ?_⟩
  rw [← xc,← show y c = p (x c) by rw [xc,yc]]
  exact (mem_filter.mp hc).2

theorem choose_pivots (o : Table A S x z y s) (i : ι) (an : A.card ≤ n) (hn : 0 < n)
    (dense : n^2 ≤ K*S.card) (G : Curve) (reg : ∀ a ∈ S, Regular G (y a))
    (r : ℕ) (av : avoids A n (2*price K r) 3) :
    ∃ (b : Fin r → ι → P) (Y : (ι → P) → Fin r → P), ∃ T ⊆ S, n^2 ≤ price K r*T.card ∧
      ∀ a ∈ T, Frame G b (x a) (Y (x a)) ∧ restDim (Y (x a)) ≤ dimQ-r := by
  induction r with
  | zero =>
    refine ⟨0,0,S,Subset.rfl,dense,fun a _ => ⟨fun j => Fin.elim0 j,?_⟩⟩
    exact Submodule.finrank_mono (conics_le _)
  | succ r ih =>
    have av' := weaken av (Nat.mul_le_mul_left 2 (price_up K r))
    obtain ⟨b,Y,T,ts,dt,h⟩ := ih av'
    obtain ⟨c,p,U,ut,du,u⟩ := cut_rows (o.sub ts) i an hn dt av' Y
    refine ⟨push c b,fun w => push (p w) (Y w),U,ut.trans ts,du,?_⟩
    intro a ha
    obtain ⟨fr,dim⟩ := h a (ut ha)
    obtain ⟨⟨e,he,ex,ez,ey⟩,de⟩ := u a ha
    refine ⟨?_,by
      change restDim (push (p (x a)) (Y (x a))) ≤ dimQ-(r+1)
      rcases de with h0|h0 <;> omega⟩
    intro j
    cases j using Fin.cases with
    | zero =>
      simp only [push_head,← ex,← ez]
      rw [show p (x e) = y e by rw [ex,ey]]
      exact ⟨reg e (ts he),_,o.cell e (ts he)⟩
    | succ j =>
      simp only [push_tail]
      exact fr j

end
end OrchardRoots.Web

#print axioms OrchardRoots.Web.choose_pivots
