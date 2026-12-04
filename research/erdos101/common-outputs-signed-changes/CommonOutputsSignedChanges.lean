import Mathlib

/-! Common outputs in a mixed table and changes of a reading on three genuine carriers. -/
namespace CommonOutputsSignedChanges

/-- A row, its column and their sum cannot all move by one nonzero step on fixed real spheres. -/
theorem common_sphere_step {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a z h : E) (ha : ‖a+h‖^2=‖a‖^2) (hz : ‖z+h‖^2=‖z‖^2)
    (hb : ‖(a+z)+h‖^2=‖a+z‖^2) : h=0 := by
  rw [norm_add_sq_real] at ha hz hb
  rw [inner_add_left] at hb
  have hh : ‖h‖^2=0 := by linarith
  exact norm_eq_zero.mp (by nlinarith)

/-- The row image can prescribe the abscissa and both measured heights at a sphere-model pivot. -/
theorem prescribe_measurements (x y z : ℝ) (h : y ≠ z) :
    let c := 1/(y-z)
    let a := 1+c*x
    let b := c*z
    (a-1)/c=x ∧ (b+1)/c=y ∧ b/c=z := by
  dsimp
  have hn := sub_ne_zero.mpr h
  constructor
  · field_simp
    ring
  constructor <;> field_simp <;> ring

/-- At a free vertical the choice of product x³ gives the Vandermonde fourth and fifth columns. -/
theorem vandermonde_probe (x : ℝ) :
    (0-1)*(0-x^3)=x^3 ∧ x*((0-1)*(0-x^3))=x^4 := by constructor <;> ring

/-- A quadratic vanishing at three different auxiliary anchor heights is zero. -/
theorem three_anchor_heights {A B C s t u : ℝ} (hst : s ≠ t) (htu : t ≠ u) (hsu : s ≠ u)
    (hs : A*s^2+B*s+C=0) (ht : A*t^2+B*t+C=0) (hu : A*u^2+B*u+C=0) :
    A=0 ∧ B=0 ∧ C=0 := by
  have h1 : (s-t)*(A*(s+t)+B)=0 := by linear_combination hs-ht
  have h2 : (t-u)*(A*(t+u)+B)=0 := by linear_combination ht-hu
  have h3 := (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hst)
  have h4 := (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr htu)
  have h5 : A*(s-u)=0 := by linear_combination h3-h4
  have hA := (mul_eq_zero.mp h5).resolve_right (sub_ne_zero.mpr hsu)
  obtain rfl := hA
  have hB : B=0 := by simpa using h3
  simp_all

/-- With distinct anchor heights, a nonzero determinant polynomial passes at most two candidates. -/
theorem two_exceptional_anchors {ι : Type*} (S : Finset ι) (t : ι → ℝ) (A B C : ℝ)
    (hi : Set.InjOn t (S : Set ι)) (hn : ¬ (A=0 ∧ B=0 ∧ C=0)) :
    (S.filter (fun i => A*(t i)^2+B*t i+C=0)).card ≤ 2 := by
  by_contra! h
  obtain ⟨i,j,k,hi',hj',hk',hij,hik,hjk⟩ := Finset.two_lt_card_iff.mp h
  have a := Finset.mem_filter.mp hi'
  have b := Finset.mem_filter.mp hj'
  have c := Finset.mem_filter.mp hk'
  exact hn (three_anchor_heights (fun eq => hij (hi a.1 b.1 eq))
    (fun eq => hjk (hi b.1 c.1 eq)) (fun eq => hik (hi a.1 c.1 eq)) a.2 b.2 c.2)

/-- The diagonal of the two neighbor sets gives exactly the eligible common alternative outputs. -/
theorem common_alternative_card {ι : Type*} [DecidableEq ι] (S T : Finset ι) (b : ι)
    (hb : b ∈ S ∩ T) : ((S.erase b) ∩ (T.erase b)).card + 1 = (S ∩ T).card := by
  have he : (S.erase b) ∩ (T.erase b) = (S ∩ T).erase b := by
    ext x
    simp only [Finset.mem_inter,Finset.mem_erase]
    tauto
  rw [he, Finset.card_erase_add_one hb]

/-- The intercept of IE has homogeneous x-coordinate [s : s+t-1] on the first connector. -/
theorem horizontal_shape_reading (s t u : ℝ) :
    (s*(1-u))/(u*((s+t-1)-s)) = s*(1-u)/(u*(t-1)) := by
  rw [show (s+t-1)-s=t-1 by ring]

/-- Renormalizing at the true third role removes the fourth role from the cyclic reading. -/
theorem rotate_reading (s t u d : ℝ) (hu : u ≠ 0) (hu1 : 1-u ≠ 0)
    (hd : d ≠ 0) (ht : t-1 ≠ 0) :
    (u*(1-d)/(d*(1-u)))*(s*(1-u)/(u*(t-1))) = s*(1-d)/(d*(t-1)) := by
  field_simp

/-- Menelaus gives the same normalized intercept starting on either oriented triangle side. -/
theorem cyclic_site (p q r : ℝ) :
    ((-1)/(q*r))/p=((-1)/(r*p))/q ∧ ((-1)/(r*p))/q=((-1)/(p*q))/r := by
  simp only [div_div]
  constructor <;> congr 1 <;> ring

/-- A repeated signed change at distinct references must fix both readings. -/
theorem distinct_reference_repetition {j k j' k' x y : ℝ} (hne : k ≠ k')
    (hj : j=k*x) (hc : 1-j=(1-k)*y) (hj' : j'=k'*x) (hc' : 1-j'=(1-k')*y) :
    x=1 ∧ y=1 ∧ j=k ∧ j'=k' := by
  have h : (k-k')*(x-y)=0 := by linear_combination hc'-hc+hj'-hj
  have he := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne))
  rw [he] at hj hj' ⊢
  have hy : y=1 := by linear_combination -hc-hj
  subst y
  simp_all

/-- If both independent reference choices must carry prescribed readings, their losses multiply. -/
theorem double_reference_bound {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (pairs : Finset (ι × κ)) (S : Finset ι) (T : Finset κ) (m : ℕ)
    (hs : S.card ≤ m) (ht : T.card ≤ m) (hp : pairs ⊆ S ×ˢ T) : pairs.card ≤ m^2 := by
  calc
    pairs.card ≤ (S ×ˢ T).card := Finset.card_le_card hp
    _ = S.card*T.card := Finset.card_product _ _
    _ ≤ m*m := Nat.mul_le_mul hs ht
    _ = m^2 := (sq m).symm

/-- A common signed change at two different-valued references forces a product of two value fibres. -/
theorem counted_signed_repetitions {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (S : Finset ι) (T : Finset κ) (g : ι → ℝ) (k : κ → ℝ) (a b : ℝ) (m : ℕ)
    (hs : (S.filter (fun i => g i=a)).card ≤ m)
    (ht : (T.filter (fun j => k j=b)).card ≤ m) (P : Finset (ι × κ))
    (hp : ∀ p ∈ P, p.1 ∈ S ∧ p.2 ∈ T ∧ g p.1 ≠ k p.2 ∧
      ∃ x y : ℝ, a=g p.1*x ∧ 1-a=(1-g p.1)*y ∧ b=k p.2*x ∧ 1-b=(1-k p.2)*y) :
    P.card ≤ m^2 := by
  apply double_reference_bound P _ _ m hs ht
  intro p h
  obtain ⟨hu,hv,hne,x,y,h1,h2,h3,h4⟩ := hp p h
  obtain ⟨_,_,ha,hb⟩ := distinct_reference_repetition hne h1 h2 h3 h4
  exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hu,ha.symm⟩,
    Finset.mem_filter.mpr ⟨hv,hb.symm⟩⟩

end CommonOutputsSignedChanges
