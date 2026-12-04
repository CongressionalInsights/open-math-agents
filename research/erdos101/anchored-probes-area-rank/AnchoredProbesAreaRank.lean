import Mathlib

/-! Supporting identities for a probe through an original row and relative areas in a shared pencil. -/
namespace AnchoredProbesAreaRank

/-- An affine fit prescribes the target pencil coordinate with homogeneous quadratic entries. -/
theorem anchored_coordinate {D A lp hp lq hq : ℝ} (hp0 : hp ≠ 0) (hq0 : hq ≠ 0)
    (h : (D/hp) * (lp/hp) * (lq/hq) = A/hp^2) : lq*(D*lp) = hq*A := by
  field_simp [hp0,hq0] at h
  linear_combination h

/-- The two point-dependent target lines have a common homogeneous cross product. -/
theorem common_target_lines (a b c d e f : ℝ) :
    a*(b*f-c*e)+b*(c*d-a*f)+c*(a*e-b*d)=0 ∧
    d*(b*f-c*e)+e*(c*d-a*f)+f*(a*e-b*d)=0 := by constructor <;> ring

/-- The value and all directional derivatives of a binary quadratic vanish at the pencil center. -/
theorem binary_quad_at_center (A B C dx dh : ℝ) :
    A*(0:ℝ)^2+B*0*0+C*0^2=0 ∧
    2*A*0*dx+B*(0*dh+dx*0)+2*C*0*dh=0 := by constructor <;> ring

/-- A nonzero target covector killing the differential forces a critical point. -/
theorem critical_of_contracted_tangent {M : Matrix (Fin 3) (Fin 3) ℝ} {l : Fin 3 → ℝ}
    (hl : l ≠ 0) (h : Matrix.vecMul l M = 0) : M.det = 0 := by
  by_contra hn
  exact hl (Matrix.eq_zero_of_vecMul_eq_zero hn h)

/-- The perturbing cubic agrees exactly at the first height and changes the other by an affine law. -/
theorem perturbed_probe {x t : ℝ} (hx : 11*x+1 ≠ 0) :
    ((26*t-1)*(24*x+1)*(11*x+1))/(11*x+1)=(26*t-1)*(24*x+1) := by
  exact (eq_div_iff hx).2 rfl |>.symm

/-- The cusp's two anchored readings in the stated projective chart. -/
theorem cusp_anchor_readings (x : ℝ) :
    (11*x+1)*(1/26:ℝ)^2+(10*x^2+2*x)*(1/26)+x^2
      = (24*x+1)*(39*x+1)/676 ∧
    (11*x+1)*(1/12:ℝ)^2+(10*x^2+2*x)*(1/12)+x^2
      = (11*x+1)*(24*x+1)/144 := by constructor <;> ring

/-- A single change shared by two different reference readings is the identity. -/
theorem change_reused_at_two_references {x y j k : ℝ} (hjk : j ≠ k)
    (hj : j*x+(1-j)*y=1) (hk : k*x+(1-k)*y=1) : x=1 ∧ y=1 := by
  have h : (j-k)*(x-y)=0 := by linear_combination hj-hk
  have he := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hjk))
  rw [he] at hj ⊢
  constructor <;> linear_combination hj

/-- Away from the identity, the signed coordinatewise change recovers the reference. -/
theorem recover_reference {x y g : ℝ} (hxy : x ≠ y) (h : g*x+(1-g)*y=1) :
    g=(1-y)/(x-y) := by
  apply (eq_div_iff (sub_ne_zero.mpr hxy)).2
  linear_combination h

/-- Equality of both pair products on the signed line J + (1-J) = 1 determines the unordered pair. -/
theorem two_pencil_products {a b c d : ℝ} (hp : a*b=c*d)
    (hc : (1-a)*(1-b)=(1-c)*(1-d)) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have hs : a+b=c+d := by linear_combination hp-hc
  have hz : (a-c)*(a-d)=0 := by linear_combination a*hs-hp
  rcases mul_eq_zero.mp hz with h | h
  · left
    constructor <;> linarith
  · right
    constructor <;> linarith

/-- Agreement at a private prime forces equality of the two coefficient residues. -/
theorem isolated_residue {F : Type*} [Field F] {c d t : F}
    (hc : c*t=1) (hd : d*t=1) : c=d := by
  have ht : t ≠ 0 := by rintro rfl; simp at hc
  exact sub_eq_zero.mp ((mul_eq_zero.mp (show (c-d)*t=0 by linear_combination hc-hd)).resolve_right ht)

/-- At each private valuation a relation among the ratios has only one nonzero coefficient. -/
theorem private_valuations_independent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ι → ℤ) (e : ι → ℤ) (hdiag : ∀ i, v i i ≠ 0)
    (hoff : ∀ i j, j ≠ i → v i j = 0) (hrel : ∀ i, ∑ j, e j * v i j = 0) :
    ∀ i, e i=0 := by
  intro i
  have hh := hrel i
  rw [Finset.sum_eq_single i] at hh
  · exact (mul_eq_zero.mp hh).resolve_right (hdiag i)
  · intro j _ hji
    simp [hoff i j hji]
  · simp

/-- Two distinct alternatives are available after excluding equality of row and column completions. -/
theorem distinct_completion_pairs {ι : Type*} [DecidableEq ι] (A B : Finset ι) :
    ((A ×ˢ B).filter (fun p => p.1 ≠ p.2)).card + (A ∩ B).card = A.card*B.card := by
  classical
  have hd : ((A ×ˢ B).filter (fun p => ¬p.1 ≠ p.2)).card = (A ∩ B).card := by
    apply Finset.card_bij (fun p _ => p.1)
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, not_not] at hp
      exact Finset.mem_inter.mpr ⟨hp.1.1,hp.2.symm ▸ hp.1.2⟩
    · rintro ⟨x,y⟩ hp ⟨z,w⟩ hq he
      simp only [Finset.mem_filter, Finset.mem_product, not_not] at hp hq
      dsimp at he hp hq
      exact Prod.ext he (hp.2.symm.trans (he.trans hq.2))
    · intro a ha
      exact ⟨(a,a),by simpa using ha,rfl⟩
  rw [← hd, Finset.card_filter_add_card_filter_not, Finset.card_product]

end AnchoredProbesAreaRank
