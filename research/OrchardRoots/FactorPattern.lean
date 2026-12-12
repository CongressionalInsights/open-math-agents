import RayQuadrics

/-!
# A constant ratio at a row

The products below are polynomial identities in a freely varying pivot.
The two cases depend on whether the line through each pair divides its
quadratic. Only one constant ratio between distinct slots is needed.
-/

namespace OrchardRoots.Motion
open MvPolynomial
open scoped Classical
noncomputable section

lemma const_prop {p q : Curve} (pn : p ≠ 0) (qn : q ≠ 0)
    (pd : p.totalDegree = 0) (qd : q.totalDegree = 0) : propTo q p := by
  have hp := (totalDegree_eq_zero_iff_eq_C (p := p)).mp pd
  have hq := (totalDegree_eq_zero_iff_eq_C (p := q)).mp qd
  have u : coeff 0 p ≠ 0 := fun e => pn (by rw [hp,e,map_zero])
  have v : coeff 0 q ≠ 0 := fun e => qn (by rw [hq,e,map_zero])
  exact ⟨coeff 0 q / coeff 0 p,div_ne_zero v u, by
    calc
      q = C (coeff 0 q) := hq
      _ = C (coeff 0 q / coeff 0 p) * C (coeff 0 p) := by rw [← map_mul,div_mul_cancel₀ _ u]
      _ = _ := by rw [← hp]⟩

lemma affine_square {a b c d : Curve} (an : a ≠ 0) (bn : b ≠ 0) (cn : c ≠ 0) (dn : d ≠ 0)
    (ha : a.totalDegree ≤ 1) (hb : b.totalDegree ≤ 1)
    (hc : c.totalDegree ≤ 1) (hd : d.totalDegree ≤ 1) (eq : a*c = b*d) :
    propTo b a ∨ propTo d a := by
  by_cases u : a.totalDegree = 1
  · rcases (prime_linear u).dvd_or_dvd (show a ∣ b*d from ⟨c,eq.symm⟩) with h|h
    · exact Or.inl (prop_dvd u hb bn h)
    exact Or.inr (prop_dvd u hd dn h)
  have e := congrArg totalDegree eq
  rw [totalDegree_mul_of_isDomain an cn,totalDegree_mul_of_isDomain bn dn] at e
  by_cases q : b.totalDegree = 0
  · exact Or.inl (const_prop an bn (by omega) q)
  exact Or.inr (const_prop an dn (by omega) (by omega))

variable {ι : Type}

def sec (x : ι → P) (i j : ι) := edge (x i) (x j)

def box (x u v : ι → P) (i j k h : ι) :=
  quad x u v i j * quad x u v k h * sec x i h * sec x k j

def ratio (x u v : ι → P) : Prop :=
  ∃ i j h, i ≠ j ∧ i ≠ h ∧ j ≠ h ∧
    propTo (quad x u v i j * sec x i h) (quad x u v i h * sec x i j)

/-- Four slots and three slots off any pair line suffice. -/
structure Room (x : ι → P) : Prop where
  four : ∃ i j k h : ι, i ≠ j ∧ i ≠ k ∧ i ≠ h ∧ j ≠ k ∧ j ≠ h ∧ k ≠ h
  off : ∀ i j, i ≠ j → ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    value (sec x i j) (x a) ≠ 0 ∧ value (sec x i j) (x b) ≠ 0 ∧
      value (sec x i j) (x c) ≠ 0

structure Pattern (x u v : ι → P) : Prop where
  inj : Function.Injective x
  nz : ∀ i j, i ≠ j → quad x u v i j ≠ 0
  swap : ∀ i j k h, box x u v i j k h = box x u v i h k j

variable {x u v : ι → P}


lemma prime_box {p q r t f g h l : Curve} (ep : Prime p) (bad : ¬ p ∣ q)
    (da : ¬ p ∣ r) (db : ¬ p ∣ t) (e : q*f*t*r=g*h*p*l) : p ∣ f := by
  have d : p ∣ q*f*t*r := e.symm ▸ (dvd_mul_of_dvd_left (dvd_mul_left p (g*h)) l)
  have a := (ep.dvd_or_dvd d).resolve_right da
  have b := (ep.dvd_or_dvd a).resolve_right db
  exact (ep.dvd_or_dvd b).resolve_left bad

lemma Pattern.divide (A : Pattern x u v) {i j a b : ι} (ij : i ≠ j)
    (bad : ¬ sec x i j ∣ quad x u v i j) (ab : a ≠ b)
    (ha : value (sec x i j) (x a) ≠ 0) (hb : value (sec x i j) (x b) ≠ 0) :
    propTo (quad x u v a b) (sec x i j * sec x a b) := by
  have ep : Prime (sec x i j) := edge_prime (A.inj.ne ij)
  have da : ¬ sec x i j ∣ sec x a j := by
    intro d
    have e := value_of_dvd (p := x i) d (edge_at_left (x i) (x j))
    rw [sec,edge_value] at e
    apply ha
    rw [sec,edge_value]
    simp only [wedge,Prod.fst_sub,Prod.snd_sub] at *
    linear_combination -e
  have db : ¬ sec x i j ∣ sec x i b := by
    intro d
    have e := value_of_dvd (p := x j) d (edge_at_right (x i) (x j))
    rw [sec,edge_value] at e
    apply hb
    rw [sec,edge_value]
    simp only [wedge,Prod.fst_sub,Prod.snd_sub] at *
    linear_combination -e
  have q := prime_box (p := sec x i j) (q := quad x u v i j) (f := quad x u v a b)
    (g := quad x u v i b) (h := quad x u v a j) (l := sec x a b)
    ep bad da db (A.swap i j a b)
  exact split_quadratic (x := x a) (z := x b) (p := sec x i j) (q := quad x u v a b)
    (edge_degree (A.inj.ne ij)) (A.nz a b ab) (quad_degree x u v a b) q
    (A.inj.ne ab) ha hb (quad_zero_left x u v a b) (quad_zero_right x u v a b)

lemma Pattern.bad_line (A : Pattern x u v) (R : Room x)
    {i j : ι} (ij : i ≠ j) (bad : ¬ sec x i j ∣ quad x u v i j) :
    ratio x u v := by
  obtain ⟨a,b,c,ab,ac,bc,ha,hb,hc⟩ := R.off i j ij
  obtain ⟨t,nt,e⟩ := A.divide ij bad ab ha hb
  obtain ⟨w,nw,f⟩ := A.divide ij bad ac ha hc
  refine ⟨a,b,c,ab,ac,bc,t/w,div_ne_zero nt nw,?_⟩
  rw [e,f]
  have key : (C (t/w) : Curve) * C w = C t := by rw [← map_mul,div_mul_cancel₀ _ nw]
  calc
    _ = C t * (sec x i j * sec x a b * sec x a c) := by ring
    _ = _ := by rw [← key]; ring

lemma Pattern.factor (A : Pattern x u v) {i j : ι} (ij : i ≠ j)
    (d : sec x i j ∣ quad x u v i j) :
    ∃ b : Curve, b ≠ 0 ∧ b.totalDegree ≤ 1 ∧ quad x u v i j = sec x i j * b := by
  obtain ⟨b,e⟩ := d
  have n := A.nz i j ij
  have q := quad_degree x u v i j
  rw [e] at n q
  have s : (sec x i j).totalDegree = 1 := edge_degree (A.inj.ne ij)
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul n) (right_ne_zero_of_mul n),s] at q
  exact ⟨b,right_ne_zero_of_mul n,by omega,e⟩

theorem Pattern.constant_ratio (A : Pattern x u v) (R : Room x) : ratio x u v := by
  by_cases all_d : ∀ i j, i ≠ j → sec x i j ∣ quad x u v i j
  · obtain ⟨i,j,k,h,ij,ik,ih,jk,jh,kh⟩ := R.four
    obtain ⟨a,an,ad,ea⟩ := A.factor ij (all_d i j ij)
    obtain ⟨b,bn,bd,eb⟩ := A.factor ih (all_d i h ih)
    obtain ⟨c,cn,cd,ec⟩ := A.factor kh (all_d k h kh)
    obtain ⟨d,dn,dd,ed⟩ := A.factor jk.symm (all_d k j jk.symm)
    have sn (p q : ι) (pq : p ≠ q) : sec x p q ≠ 0 :=
      (edge_prime (A.inj.ne pq)).ne_zero
    have e : a*c = b*d := by
      apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (sn _ _ ij) (sn _ _ kh))
        (mul_ne_zero (sn _ _ ih) (sn _ _ jk.symm)))
      have eq := A.swap i j k h
      unfold box at eq
      rw [ea,eb,ec,ed] at eq
      linear_combination eq
    rcases affine_square an bn cn dn ad bd cd dd e with ⟨t,h₁,tb⟩ | ⟨t,h₁,td⟩
    · refine ⟨i,h,j,ih,ij,jh.symm,t,h₁,?_⟩
      rw [ea,eb,tb]
      ring
    refine ⟨j,k,i,jk,ij.symm,ik.symm,t,h₁,?_⟩
    rw [quad_flip _ _ _ k j,quad_flip _ _ _ i j,ed,ea,td]
    unfold sec
    rw [edge_flip (x k) (x j),edge_flip (x i) (x j)]
    ring
  push Not at all_d
  obtain ⟨i,j,ij,bad⟩ := all_d
  exact A.bad_line R ij bad

end
end OrchardRoots.Motion

#print axioms OrchardRoots.Motion.Pattern.constant_ratio
