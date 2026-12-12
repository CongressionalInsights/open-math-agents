import MapIncidences
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Affine coordinates for spatial directions and their secants
-/
namespace OrchardRoots.Spatial
open Finset Homot
open scoped Classical
noncomputable section

abbrev Plane := ℝ × ℝ
abbrev Space := ℝ × Plane

def cut (Q : Finset Plane) (a b c : ℝ) :=
  Q.filter fun z => a*z.1+b*z.2=c

lemma line_parameter {a b c : ℝ} (ab : a ≠ 0 ∨ b ≠ 0) {z w x : Plane} (zw : z ≠ w)
    (hz : a*z.1+b*z.2=c) (hw : a*w.1+b*w.2=c) (hx : a*x.1+b*x.2=c) :
    ∃ t : ℝ, x = z + t • (w-z) := by
  by_cases f : w.1 = z.1
  · have s : w.2 ≠ z.2 := fun e => zw (Prod.ext f.symm e.symm)
    have zero : b*(w.2-z.2) = 0 := by rw [f] at hw; linarith
    obtain rfl := (mul_eq_zero.mp zero).resolve_right (sub_ne_zero.mpr s)
    have nz : a ≠ 0 := ab.resolve_right (not_not.mpr rfl)
    have e : x.1 = z.1 := mul_left_cancel₀ nz (by linarith)
    refine ⟨(x.2-z.2)/(w.2-z.2),Prod.ext ?_ ?_⟩
    · simp [e,f]
    · change x.2 = z.2 + (x.2-z.2)/(w.2-z.2)*(w.2-z.2)
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr s)]
      ring
  · have nz : b ≠ 0 := by
      intro e
      have na : a ≠ 0 := ab.resolve_right (by simp [e])
      apply f
      exact mul_left_cancel₀ na (by rw [e] at hw hz; linarith)
    refine ⟨(x.1-z.1)/(w.1-z.1),Prod.ext ?_ ?_⟩
    · change x.1 = z.1 + (x.1-z.1)/(w.1-z.1)*(w.1-z.1)
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr f)]
      ring
    · change x.2 = z.2 + (x.1-z.1)/(w.1-z.1)*(w.2-z.2)
      have ne := sub_ne_zero.mpr f
      field_simp
      apply mul_left_cancel₀ nz
      linear_combination (w.1-z.1)*hx - (x.1-z.1)*hw + (x.1-w.1)*hz

/-- The only incidence input used in the spatial direction argument. -/
def SecantBound : Prop :=
  ∀ B : ℕ, 0 < B → ∃ M : ℕ, 0 < M ∧
    ∀ n : ℕ, 2*B ≤ n → ∀ Q : Finset Plane, Q.card ≤ n^2 →
      ∃ U : Finset (Finset Plane), U.card ≤ M*n ∧
        ∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) → n ≤ B*(cut Q a b c).card →
          cut Q a b c ∈ U

def lift (d : Plane) : Space := (1,d)
def dir (p r : Space) : Plane := (p.1-r.1)⁻¹ • (p.2-r.2)
def valid (D : Finset Plane) (p r : Space) : Prop :=
  p.1 ≠ r.1 ∧ dir p r ∈ D

lemma along {p r : Space} (h : p.1 ≠ r.1) :
    p-r = (p.1-r.1) • lift (dir p r) := by
  ext <;> simp [dir,lift,← mul_smul,sub_ne_zero.mpr h]

def sec (d e : Plane) : Plane :=
  let m := (e.2-d.2)/(e.1-d.1)
  (m,d.2-m*d.1)

def Through (z d : Plane) : Prop := d.2 = z.1*d.1 + z.2

lemma first (d e : Plane) : Through (sec d e) d := by
  unfold Through sec
  dsimp
  ring

lemma second {d e : Plane} (ne : d.1 ≠ e.1) : Through (sec d e) e := by
  unfold Through sec
  dsimp
  have h := sub_ne_zero.mpr ne.symm
  field_simp
  ring

lemma unique_sec {z w d e : Plane} (ne : d.1 ≠ e.1) (zd : Through z d)
    (ze : Through z e) (wd : Through w d) (we : Through w e) : z = w := by
  unfold Through at *
  have eq : z.1 = w.1 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr ne)
    linarith
  exact Prod.ext eq (by rw [eq] at zd; linarith)

lemma through_line {T : Finset Plane} {z : Plane} (on : ∀ d ∈ T, Through z d) :
    ∀ d ∈ T, ∃ t : ℝ, d = ((0,z.2) : Plane) + t • ((1,z.1) : Plane) := by
  intro d hd
  refine ⟨d.1,Prod.ext (by simp) ?_⟩
  have h := on d hd
  unfold Through at h
  simp [h,add_comm,mul_comm]

/-- Restricting to a nonvertical family of direction pairs will cost at most k. -/
def separated (D : Finset Plane) : Prop := Set.InjOn (fun d : Plane => d.1) (↑D)
def secants (D : Finset Plane) := (D ×ˢ D).image fun z => sec z.1 z.2
def residue (p : Space) (z : Plane) := p.2.2-p.2.1*z.1-p.1*z.2

lemma res_lift (s : ℝ) (d : Plane) (z : Plane) :
    residue (s • lift d) z = s * residue (lift d) z := by
  simp [residue,lift]
  ring

lemma res_sub (p q : Space) (z : Plane) :
    residue (p-q) z = residue p z - residue q z := by
  simp [residue]
  ring

lemma zero_iff (d z : Plane) : residue (lift d) z = 0 ↔ Through z d := by
  simp only [residue,lift,Through]
  constructor <;> intro e <;> linarith

def pencil (D : Finset Plane) (p q : Space) :=
  cut (secants D) (p.2.1-q.2.1) (p.1-q.1) (p.2.2-q.2.2)

lemma mem_pencil {p q : Space} {D : Finset Plane} {z : Plane} :
    z ∈ pencil D p q ↔ z ∈ secants D ∧ residue p z = residue q z := by
  rw [pencil,cut,mem_filter]
  simp only [residue]
  constructor <;> intro h <;> exact ⟨h.1,by linarith [h.2]⟩

lemma sec_pencil {p q r : Space} {D : Finset Plane} (sep : separated D)
    (hp : valid D p r) (hq : valid D q r) (ne : dir p r ≠ dir q r) :
    sec (dir p r) (dir q r) ∈ pencil D p q := by
  refine mem_pencil.mpr ⟨mem_image.mpr ⟨(dir p r,dir q r),mem_product.mpr ⟨hp.2,hq.2⟩,rfl⟩,?_⟩
  let z := sec (dir p r) (dir q r)
  have h (x : Space) (m : x.1 ≠ r.1) (on : Through z (dir x r)) :
      residue x z = residue r z := by
    rw [← sub_eq_zero,← res_sub,along m,res_lift,(zero_iff ..).mpr on,mul_zero]
  exact (h p hp.1 (first ..)).trans (h q hq.1
    (second (fun e => ne (sep hp.2 hq.2 e)))).symm

end
end OrchardRoots.Spatial
