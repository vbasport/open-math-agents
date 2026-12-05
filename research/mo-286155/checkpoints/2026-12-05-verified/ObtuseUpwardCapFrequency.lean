import ObtuseTiltOnlyTermination
import ObtuseRotatingRepeatBound
import ObtuseReflectingTiltRuns
import MirrorReflectingWordSpread

namespace OMA.S_mo_286155.ObtuseUpwardCapFrequency

open TrapezoidBase ObtuseWedgePhase MirrorEndpointEvents MirrorTipConventions
open ObtuseDirectTipAim ObtuseRotatingRepeatBound

private noncomputable def radialLoss {n : ℕ} (height : Fin n → Option ℝ) (i : Fin n) (v : Point) : ℝ :=
  (height i).elim 0 (fun h => 2*h*v.2)

/-- The horizontal mirror removes twice its height times the incoming
vertical component from the radial projection. A tilt through the apex
preserves the projection at the reflection point. -/
private theorem radial_step {n : ℕ} {ms : Fin n → Mirror} {height : Fin n → Option ℝ}
    {K : ℝ} (shape : ∀ i, match height i with
      | some h => base (ms i) h ∧ 0≤h ∧ h≤K
      | none => ∃ p, side (ms i) p 0)
    {r : Ray} {i : Fin n} {t : ℝ} (hit : ClosedContact r (ms i) t) :
    dot (afterHit r (ms i) t).origin (afterHit r (ms i) t).direction =
      dot r.origin r.direction+t*dot r.direction r.direction-radialLoss height i r.direction := by
  let z := advance r.origin r.direction t
  have flight : dot z r.direction=dot r.origin r.direction+t*dot r.direction r.direction := by
    dsimp only [z,dot,advance]
    ring
  change dot z (reflected (ms i) r.direction)=_
  rw [←flight]
  have form := shape i
  cases eq : height i with
  | none =>
    rw [eq] at form
    obtain ⟨p,line⟩ := form
    rw [(ObtusePhaseTermination.radial_reflection line r.direction z
      (side_at_closed_point line hit.2.1)).1]
    simp [radialLoss,eq]
  | some h =>
    rw [eq] at form
    have position : z.2=h := level_at_closed_point form.1 hit.2.1
    have bounce := reflected_base form.1 r.direction.1 r.direction.2
    rw [Prod.eta] at bounce
    rw [bounce]
    simp only [dot,position,radialLoss,eq,Option.elim_some]
    ring

private theorem energy_comparison (v : Point) :
    dot v v≤(length₁ v)^2 ∧ (length₁ v)^2≤2*dot v v := by
  have cross := mul_nonneg (abs_nonneg v.1) (abs_nonneg v.2)
  have square := sq_nonneg (|v.1|-|v.2|)
  dsimp only [dot,length₁]
  constructor <;> nlinarith only [cross,square,sq_abs v.1,sq_abs v.2]

private theorem component_bound {u v : Point} (same : dot u u=dot v v) :
    |u.1|≤length₁ v ∧ |u.2|≤length₁ v := by
  have energy := (energy_comparison v).1
  have pos : 0≤length₁ v := add_nonneg (abs_nonneg _) (abs_nonneg _)
  constructor
  · apply (sq_le_sq₀ (abs_nonneg _) pos).mp
    rw [sq_abs]
    dsimp only [dot] at same energy
    nlinarith only [same,energy,sq_nonneg u.2]
  · apply (sq_le_sq₀ (abs_nonneg _) pos).mp
    rw [sq_abs]
    dsimp only [dot] at same energy
    nlinarith only [same,energy,sq_nonneg u.1]

private noncomputable def radialAt (c z v : Point) : ℝ :=
  dot (z.1-c.1,z.2-c.2) v

private theorem radial_at_flight (c : Point) (r : Ray) (t : ℝ) :
    radialAt c (advance r.origin r.direction t) r.direction =
      radialAt c r.origin r.direction+t*dot r.direction r.direction := by
  dsimp [radialAt,dot,advance]
  ring

private theorem radial_at_horizontal {m : Mirror} {c z v : Point} {h : ℝ}
    (flat : base m h) (contact : z∈m.closedSegment) :
    radialAt c z (reflected m v)=radialAt c z v-2*(h-c.2)*v.2 := by
  have height := level_at_closed_point flat contact
  have turn := reflected_base flat v.1 v.2
  rw [Prod.eta] at turn
  rw [turn]
  dsimp [radialAt,dot]
  rw [height]
  ring

private theorem radial_at_tilt {m : Mirror} {p q K : ℝ} {z v : Point}
    (tilt : side m q 0) (contact : z∈m.closedSegment) :
    radialAt (p*K,K) z (reflected m v)=radialAt (p*K,K) z v+
      ((q-p)*K)*AcuteCapRates.kick q v.1 v.2 := by
  have coord := sub_eq_zero.mp (side_at_closed_point tilt contact)
  have turn := AcuteCapRates.reflection tilt v.1 v.2
  rw [Prod.eta] at turn
  rw [turn]
  dsimp [radialAt,dot,AcuteCapRates.turn]
  rw [coord]
  ring

private theorem trace_radial_bounds {n : ℕ} {ms : Fin n → Mirror} {c : Point} {R δ : ℝ}
    (radius : 0≤R)
    (box : ∀ i z, z∈(ms i).closedSegment → |z.1-c.1|≤R ∧ |z.2-c.2|≤R)
    (gap : ∀ i j, i≠j → ∀ z∈(ms i).closedSegment, ∀ w∈(ms j).closedSegment,
      δ≤MirrorSeparation.distance z w)
    (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ)
    (steps : ∀ j, ClosedFirst ms (r j) (i j) (t j) ∧ r (j+1)=afterHit (r j) (ms (i j)) (t j)) :
    let v := (r 0).direction
    let S := length₁ v
    let E := dot v v
    ∀ j, 0<j → dot (r j).direction (r j).direction=E ∧
      |radialAt c (r j).origin (r j).direction|≤2*R*S ∧ δ*S≤4*(t j*E) := by
  intro v S E
  have same (j : ℕ) : dot (r j).direction (r j).direction=E := by
    induction j with
    | zero => rfl
    | succ j ih => rw [(steps j).2]; exact (ObtuseReturnPressure.conserve_motion _ _).trans ih
  have Snonnegative : 0≤S := add_nonneg (abs_nonneg _) (abs_nonneg _)
  intro j positive
  obtain ⟨k,member⟩ : ∃ k, (r j).origin∈(ms k).closedSegment := by
    cases j with
    | zero => omega
    | succ j => rw [(steps j).2]; exact ⟨i j,(steps j).1.1.2.1⟩
  obtain ⟨x,y⟩ := box k _ member
  obtain ⟨u,w⟩ := component_bound (same j)
  refine ⟨same j, ?_, ?_⟩
  · unfold radialAt dot
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    calc
      _ ≤ R*S+R*S := add_le_add (mul_le_mul x u (abs_nonneg _) radius)
        (mul_le_mul y w (abs_nonneg _) radius)
      _ = _ := by ring
  · have contact := (steps j).1.1
    have different : k≠i j := fun eq =>
      ObtuseProjectionTrimming.no_contact_from_own_segment (eq ▸ member) contact
    have distance := gap k (i j) different _ member _ contact.2.1
    rw [ObtuseReturnPressure.flight_distance _ _ _ contact.1.le] at distance
    have gain := distance.trans (mul_le_mul_of_nonneg_left (add_le_add u w) contact.1.le)
    have square : S^2≤2*E := (energy_comparison v).2
    have value := mul_le_mul_of_nonneg_right gain Snonnegative
    have scaled := mul_le_mul_of_nonneg_left square contact.1.le
    nlinarith only [value,scaled]

/-- In any sufficiently long block, either the lower horizontal mirror
is hit from above, or the other tilt makes a radial loss at the corner
of the chosen tilt and the upper mirror. The loss has a positive lower
bound relative to launch speed, independent of the itinerary. -/
theorem uniform_far_corner_pressure {n : ℕ} (ms : Fin n → Mirror) {P Q C D : Fin n}
    {p q H K : ℝ} (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (different : ∀ i j, i≠j → MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ η>0, ∃ B : ℕ, ∀ (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ),
      (r 0).direction≠(0,0) →
      (∀ j, ClosedFirst ms (r j) (i j) (t j) ∧ r (j+1)=afterHit (r j) (ms (i j)) (t j)) →
      ∀ a : ℕ, ∃ j, a<j ∧ j≤a+B ∧
        ((i j=C ∧ η*length₁ (r 0).direction < 2*(H-K)*(r j).direction.2) ∨
         (i j=Q ∧ η*length₁ (r 0).direction <
          -(((q-p)*K)*AcuteCapRates.kick q (r j).direction.1 (r j).direction.2))) := by
  let c : Point := (p*K,K)
  obtain ⟨δ,positive,gap⟩ := MirrorSeparation.finite ms different disjoint
  obtain ⟨R,radius,box⟩ := UnboundedCell.closed_mirror_box ms c
  obtain ⟨B,large⟩ := exists_nat_gt (32*R/δ)
  refine ⟨δ/8,div_pos positive (by norm_num),B,?_⟩
  intro r i t moving steps a
  let v := (r 0).direction
  let S := length₁ v
  let E := dot v v
  let J (j : ℕ) := radialAt c (r j).origin (r j).direction
  have Snonnegative : 0≤S := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have Spos : 0<S := by
    apply lt_of_le_of_ne Snonnegative
    intro zero
    have square : E≤S^2 := (energy_comparison v).1
    rw [←zero,zero_pow (by decide)] at square
    exact (not_le_of_gt (ObtusePhaseTermination.energy_positive moving)) square
  have estimates := trace_radial_bounds radius box gap r i t steps
  have startBound : -(2*R*S)≤J (a+1) := (abs_le.mp (estimates (a+1) (by omega)).2.1).1
  have endBound : J (a+1+B)≤2*R*S := (abs_le.mp (estimates (a+1+B) (by omega)).2.1).2
  by_contra! absent
  have increment (j : ℕ) (lo : a<j) (hi : j≤a+B) : δ*S/8≤J (j+1)-J j := by
    obtain ⟨energy,_,flight⟩ := estimates j (by omega)
    let z := advance (r j).origin (r j).direction (t j)
    have hit := (steps j).1.1.2.1
    have arrival : radialAt c z (r j).direction=J j+t j*E := by
      rw [radial_at_flight,energy]
    have bounce : J (j+1)=radialAt c z (reflected (ms (i j)) (r j).direction) := by
      unfold J
      rw [(steps j).2]
      rfl
    have margin : 0≤δ*S := mul_nonneg positive.le Snonnegative
    rcases complete (i j) with atP | atQ | atC | atD
    · rw [atP,radial_at_tilt left (atP ▸ hit),sub_self,zero_mul,zero_mul,add_zero,arrival] at bounce
      linarith only [bounce,flight,margin]
    · rw [atQ,radial_at_tilt right (atQ ▸ hit),arrival] at bounce
      have bound := (absent j lo hi).2 atQ
      change -(((q-p)*K)*AcuteCapRates.kick q (r j).direction.1 (r j).direction.2)≤δ/8*S at bound
      linarith only [bounce,flight,bound]
    · rw [atC,radial_at_horizontal near (atC ▸ hit),arrival] at bounce
      have bound := (absent j lo hi).1 atC
      change 2*(H-K)*(r j).direction.2≤δ/8*S at bound
      change J (j+1)=J j+t j*E-2*(H-K)*(r j).direction.2 at bounce
      linarith only [bounce,flight,bound]
    · rw [atD,radial_at_horizontal far (atD ▸ hit),arrival] at bounce
      change J (j+1)=J j+t j*E-2*(K-K)*(r j).direction.2 at bounce
      simp only [sub_self,mul_zero,zero_mul,sub_zero] at bounce
      linarith only [bounce,flight,margin]
  have total (b : ℕ) (range : b≤B) : (b:ℝ)*(δ*S/8)≤J (a+1+b)-J (a+1) := by
    induction b with
    | zero => simp
    | succ b ih =>
      have front := ih (by omega)
      have last := increment (a+1+b) (by omega) (by omega)
      rw [show a+1+(b+1)=(a+1+b)+1 by omega]
      push_cast
      linarith only [front,last]
  have bound := total B le_rfl
  have loss := (div_lt_iff₀ positive).mp large
  have contrad := mul_lt_mul_of_pos_right loss Spos
  nlinarith only [bound,startBound,endBound,contrad]

/-- Every long block in a four-mirror layout has either a downward
lower arrival or an inward arrival at each of the two tilted supports. -/
theorem uniform_inward_tilts_or_downward_lower {n : ℕ} (ms : Fin n → Mirror) {P Q C D : Fin n}
    {p q H K : ℝ} (ordered : p<q) (levels : H<K) (upper : 0<K)
    (left : side (ms P) p 0) (right : side (ms Q) q 0) (near : base (ms C) H) (far : base (ms D) K)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ B : ℕ, ∀ (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ),
      (r 0).direction≠(0,0) →
      (∀ j, ClosedFirst ms (r j) (i j) (t j) ∧ r (j+1)=afterHit (r j) (ms (i j)) (t j)) →
      ∀ a : ℕ,
        (∃ j, a<j ∧ j≤a+B ∧ i j=C ∧ (r j).direction.2<0) ∨
        ((∃ j, a<j ∧ j≤a+B ∧ i j=P ∧ sideValue p (r j).direction<0) ∧
         (∃ j, a<j ∧ j≤a+B ∧ i j=Q ∧ 0<sideValue q (r j).direction)) := by
  have different := ObtuseFourReturns.distinct_layout ms P Q C D p q H K levels ordered
    complete left right near far
  have swapped (i : Fin n) : i=Q ∨ i=P ∨ i=C ∨ i=D := by
    rcases complete i with atP | atQ | horizontal
    · exact .inr (.inl atP)
    · exact .inl atQ
    · exact .inr (.inr horizontal)
  obtain ⟨ηP,marginP,BP,pressureP⟩ := uniform_far_corner_pressure ms left right near far
    complete different disjoint
  obtain ⟨ηQ,marginQ,BQ,pressureQ⟩ := uniform_far_corner_pressure ms right left near far
    swapped different disjoint
  refine ⟨max BP BQ,?_⟩
  intro r i t moving steps a
  have speed : 0≤length₁ (r 0).direction := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have lower_down {η : ℝ} (margin : 0≤η) {v : Point}
      (loss : η*length₁ (r 0).direction < 2*(H-K)*v.2) : v.2<0 := by
    apply neg_of_mul_pos_right ((mul_nonneg margin speed).trans_lt loss)
    exact (mul_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr levels)).le
  obtain ⟨j,afterJ,byJ,jLoss⟩ := pressureP r i t moving steps a
  obtain ⟨k,afterK,byK,kLoss⟩ := pressureQ r i t moving steps a
  have inBlockJ := byJ.trans (Nat.add_le_add_left (le_max_left BP BQ) a)
  have inBlockK := byK.trans (Nat.add_le_add_left (le_max_right BP BQ) a)
  rcases jLoss with ⟨lower,down⟩ | ⟨atQ,lossQ⟩
  · exact .inl ⟨j,afterJ,inBlockJ,lower,lower_down marginP.le down⟩
  rcases kLoss with ⟨lower,down⟩ | ⟨atP,lossP⟩
  · exact .inl ⟨k,afterK,inBlockK,lower,lower_down marginQ.le down⟩
  have inwardQ : 0<sideValue q (r j).direction := by
    by_contra! outward
    have kickNonneg : 0≤AcuteCapRates.kick q (r j).direction.1 (r j).direction.2 := by
      exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (sub_nonpos.mp outward)))
        (AcuteCapRates.denom_pos _).le
    have lossNonpos := neg_nonpos.mpr
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr ordered.le) upper.le) kickNonneg)
    exact (not_lt_of_ge ((mul_nonneg marginP.le speed).trans' lossNonpos)) lossQ
  have inwardP : sideValue p (r k).direction<0 := by
    by_contra! outward
    have kickNonpos : AcuteCapRates.kick p (r k).direction.1 (r k).direction.2≤0 := by
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr (sub_nonneg.mp outward)))
        (AcuteCapRates.denom_pos _).le
    have lossNonpos := neg_nonpos.mpr
      (mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ordered.le) upper.le)
        kickNonpos)
    exact (not_lt_of_ge ((mul_nonneg marginQ.le speed).trans' lossNonpos)) lossP
  exact .inr ⟨⟨k,afterK,inBlockK,atP,inwardP⟩,⟨j,afterJ,inBlockJ,atQ,inwardQ⟩⟩

/-- A horizontal contact with upward incoming vertical component
exceeding the chosen fraction of the launch's coordinate speed. -/
def SteepUpwardCap {n : ℕ} (height : Fin n → Option ℝ) (i : Fin n) (v : Point)
    (threshold : ℝ) : Prop := (height i).isSome=true ∧ threshold<v.2

noncomputable def steepUpwardCount {n : ℕ} (height : Fin n → Option ℝ)
    (r : ℕ → Ray) (i : ℕ → Fin n) (threshold : ℝ) (a count : ℕ) : ℕ := by
  classical
  exact (List.range' a count).countP fun j => decide (SteepUpwardCap height (i j) (r j).direction threshold)

open scoped Classical in
private theorem steepUpwardCount_succ {n : ℕ} (height : Fin n → Option ℝ)
    (r : ℕ → Ray) (i : ℕ → Fin n) (threshold : ℝ) (a count : ℕ) :
    steepUpwardCount height r i threshold a (count+1) =
      steepUpwardCount height r i threshold (a+1) count+
       (if SteepUpwardCap height (i a) (r a).direction threshold then 1 else 0) := by
  classical
  by_cases atCap : SteepUpwardCap height (i a) (r a).direction threshold <;>
    simp [steepUpwardCount,List.range'_succ,atCap]

/-- A long block of actual reflections needs many non-grazing upward
horizontal arrivals. The bound depends on the separation and size of
the mirror layout and is insensitive to the launch speed. -/
theorem steep_upward_frequency {n : ℕ} {ms : Fin n → Mirror}
    (height : Fin n → Option ℝ) {K R δ η : ℝ} (cap : 0≤K) (radius : 0≤R) (eta : 0≤η)
    (shape : ∀ i, match height i with
      | some h => base (ms i) h ∧ 0≤h ∧ h≤K
      | none => ∃ p, side (ms i) p 0)
    (box : ∀ i z, z∈(ms i).closedSegment → |z.1|≤R ∧ |z.2|≤R)
    (gap : ∀ i j, i≠j → ∀ z∈(ms i).closedSegment, ∀ w∈(ms j).closedSegment,
      δ≤MirrorSeparation.distance z w)
    (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ)
    (moving : (r 0).direction≠(0,0))
    (steps : ∀ j, ClosedFirst ms (r j) (i j) (t j) ∧ r (j+1)=afterHit (r j) (ms (i j)) (t j))
    (a count : ℕ) (afterFirst : 0<a) :
    (count:ℝ)*(δ-8*K*η)≤16*R+8*K*(steepUpwardCount height r i (η*length₁ (r 0).direction) a count : ℝ) := by
  classical
  let v := (r 0).direction
  let S := length₁ v
  let E := dot v v
  let Q (j : ℕ) := dot (r j).origin (r j).direction
  let hits := steepUpwardCount height r i (η*S)
  have Epos : 0<E := ObtusePhaseTermination.energy_positive moving
  have Snonnegative : 0≤S := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have Spos : 0<S := by
    have inequality : E≤S^2 := (energy_comparison v).1
    exact lt_of_le_of_ne Snonnegative (by intro zero; rw [←zero,zero_pow (by decide)] at inequality; linarith)
  have estimates := trace_radial_bounds (c:=(0,0)) radius
    (fun j z hz => by simpa using box j z hz) gap r i t steps
  have projection (j : ℕ) (positive : 0<j) : -(2*R*S)≤Q j ∧ Q j≤2*R*S := by
    apply abs_le.mp
    simpa [Q,radialAt] using (estimates j positive).2.1
  have loss (j : ℕ) (positive : 0<j) : radialLoss height (i j) (r j).direction≤
      2*K*S*(η+(if SteepUpwardCap height (i j) (r j).direction (η*S) then 1 else 0)) := by
    have threshold : 0≤η*S := mul_nonneg eta Snonnegative
    have magnitude := (component_bound (estimates j positive).1).2
    have profile := shape (i j)
    cases tag : height (i j) with
    | none =>
      simp only [radialLoss,SteepUpwardCap,tag,Option.elim_none,Option.isSome_none,
        Bool.false_eq_true,false_and,if_false,add_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) cap) Snonnegative) eta
    | some h =>
      rw [tag] at profile
      have hBound : 0≤h ∧ h≤K := profile.2
      simp only [radialLoss,SteepUpwardCap,tag,Option.elim_some,Option.isSome_some,true_and]
      by_cases steep : η*S<(r j).direction.2
      · rw [if_pos steep]
        have rise := threshold.trans_lt steep
        have high := (le_abs_self _).trans magnitude
        have left := mul_le_mul hBound.2 high rise.le cap
        have right := mul_nonneg (mul_nonneg cap Snonnegative) eta
        nlinarith only [left,right]
      · rw [if_neg steep,add_zero]
        have left := mul_le_mul_of_nonneg_left (le_of_not_gt steep) hBound.1
        have right := mul_le_mul_of_nonneg_right hBound.2 threshold
        nlinarith only [left,right]
  have perStep (j : ℕ) (positive : 0<j) :
      S*(δ-8*K*η)≤4*(Q (j+1)-Q j)+
        8*K*S*(if SteepUpwardCap height (i j) (r j).direction (η*S) then 1 else 0) := by
    obtain ⟨energy,_,flight⟩ := estimates j positive
    have change := radial_step shape (steps j).1.1
    rw [←(steps j).2,energy] at change
    change Q (j+1)=Q j+t j*E-radialLoss height (i j) (r j).direction at change
    nlinarith only [flight,loss j positive,change]
  have total (count a : ℕ) (positive : 0<a) :
      (count:ℝ)*S*(δ-8*K*η)≤4*(Q (a+count)-Q a)+8*K*S*(hits a count:ℝ) := by
    induction count generalizing a with
    | zero => simp [hits,steepUpwardCount]
    | succ count ih =>
      have previous := ih (a+1) (by omega)
      rw [show a+1+count=a+(count+1) by omega] at previous
      rw [show hits a (count+1)=hits (a+1) count+
        (if SteepUpwardCap height (i a) (r a).direction (η*S) then 1 else 0) from
          steepUpwardCount_succ height r i (η*S) a count]
      push_cast
      by_cases atCap : SteepUpwardCap height (i a) (r a).direction (η*S)
      · simp only [atCap,if_true]
        have step := perStep a positive
        rw [if_pos atCap] at step
        nlinarith only [previous,step]
      · simp only [atCap,if_false]
        have step := perStep a positive
        rw [if_neg atCap] at step
        nlinarith only [previous,step]
  have bound := total count a afterFirst
  have start := (projection a afterFirst).1
  have finish := (projection (a+count) (by omega)).2
  apply le_of_mul_le_mul_left _ Spos
  change S*((count:ℝ)*(δ-8*K*η))≤S*(16*R+8*K*(hits a count:ℝ))
  nlinarith only [bound,start,finish]

/-- Between any two sufficiently distant reflection indices, there
is an upward horizontal arrival with slope bounded away from grazing.
The spacing and incidence margin depend only on the mirror layout. -/
theorem uniform_steep_upward_caps {n : ℕ} (ms : Fin n → Mirror)
    (height : Fin n → Option ℝ) {K : ℝ} (cap : 0<K)
    (shape : ∀ i, match height i with
      | some h => base (ms i) h ∧ 0≤h ∧ h≤K
      | none => ∃ p, side (ms i) p 0)
    (different : ∀ i j, i≠j → MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ η>0, ∃ B : ℕ, ∀ (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ),
      (r 0).direction≠(0,0) →
      (∀ j, ClosedFirst ms (r j) (i j) (t j) ∧ r (j+1)=afterHit (r j) (ms (i j)) (t j)) →
      ∀ a : ℕ, ∃ j, a<j ∧ j≤a+B ∧
        SteepUpwardCap height (i j) (r j).direction (η*length₁ (r 0).direction) := by
  classical
  obtain ⟨δ,positive,gap⟩ := MirrorSeparation.finite ms different disjoint
  obtain ⟨R,nonnegative,box⟩ := UnboundedCell.closed_mirror_box ms (0,0)
  let η := δ/(16*K)
  have denominator : 0<16*K := mul_pos (by norm_num) cap
  have eta : 0<η := div_pos positive denominator
  have margin : δ-8*K*η=δ/2 := by
    have formula : η*(16*K)=δ := div_mul_cancel₀ _ denominator.ne'
    linarith only [formula]
  obtain ⟨B,large⟩ := exists_nat_gt (32*R/δ)
  refine ⟨η,eta,B,?_⟩
  intro r i t moving steps a
  have tight := steep_upward_frequency height cap.le nonnegative eta.le shape
    (fun j z member => by simpa using box j z member) gap r i t moving steps (a+1) B (by omega)
  by_contra! absent
  have empty : steepUpwardCount height r i (η*length₁ (r 0).direction) (a+1) B=0 := by
    unfold steepUpwardCount
    apply List.countP_eq_zero.mpr
    intro j member
    have bounds := List.mem_range'.mp member
    intro yes
    exact absent j (by omega) (by omega) (of_decide_eq_true yes)
  rw [margin,empty] at tight
  have longer := (div_lt_iff₀ positive).mp large
  norm_num at tight
  linarith only [tight,longer]

/-- One finite collection of words suffices for every physical return
to a horizontal mirror with a uniformly non-grazing downward departure. -/
theorem finite_words_to_steep_cap {n : ℕ} (ms : Fin n → Mirror)
    (height : Fin n → Option ℝ) {K : ℝ} (cap : 0<K)
    (shape : ∀ i, match height i with
      | some h => base (ms i) h ∧ 0≤h ∧ h≤K
      | none => ∃ p, side (ms i) p 0)
    (different : ∀ i j, i≠j → MirrorSeparation.DistinctSupports (ms i) (ms j))
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ η>0, ∃ words : List (List (Fin n)), ∀ (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ),
      (r 0).direction≠(0,0) →
      (∀ j, ClosedFirst ms (r j) (i j) (t j) ∧ r (j+1)=afterHit (r j) (ms (i j)) (t j)) →
      ∀ a : ℕ, ∃ j>a, ∃ word∈words,
        word≠[] ∧ ClosedFollows ms word (r (a+1)) (r (j+1)) ∧
        ∃ h, height (i j)=some h ∧ (r (j+1)).origin.2=h ∧
          (r (j+1)).direction.2 < -(η*length₁ (r 0).direction) := by
  obtain ⟨η,positive,B,regular⟩ := uniform_steep_upward_caps ms height cap shape different disjoint
  refine ⟨η,positive,MirrorWordUnfold.words n B,?_⟩
  intro r i t moving steps a
  obtain ⟨j,after,within,tag,rises⟩ := regular r i t moving steps a
  let word := (List.range' (a+1) (j-a)).map i
  have size : word.length=j-a := by simp [word]
  have withinWord : word.length≤B := by rw [size]; omega
  have nonempty : word≠[] := by
    intro empty
    rw [empty,List.length_nil] at size
    omega
  have path := ObtuseReflectingTiltRuns.indexed_closed_block r i t steps (a+1) (j-a)
  rw [show a+1+(j-a)=j+1 by omega] at path
  refine ⟨j,after,word,MirrorWordUnfold.mem_words B word withinWord,nonempty,path,?_⟩
  cases horizontal : height (i j) with
  | none => simp [horizontal] at tag
  | some h =>
    have profile := shape (i j)
    rw [horizontal] at profile
    refine ⟨h,rfl,?_,?_⟩
    · rw [(steps j).2]
      exact level_at_closed_point profile.1 (steps j).1.1.2.1
    · rw [(steps j).2]
      have turn := reflected_base profile.1 (r j).direction.1 (r j).direction.2
      rw [Prod.eta] at turn
      change (reflected (ms (i j)) (r j).direction).2 < _
      rw [turn]
      exact neg_lt_neg rises

/-- In the four-mirror layout, if an open angular interval contains
no escape, it contains a nonperiodic ray that repeatedly returns to
the non-grazing horizontal section using a finite set of words. -/
theorem trapped_interval_has_nonperiodic_steep_returns {n : ℕ} (ms : Fin n → Mirror)
    (P Q C D : Fin n) {p q H K : ℝ} (ordered : p<q) (positiveH : 0≤H) (levels : H<K)
    (complete : ∀ i, i=P ∨ i=Q ∨ i=C ∨ i=D)
    (left : side (ms P) p 0) (right : side (ms Q) q 0)
    (near : base (ms C) H) (far : base (ms D) K)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment) :
    ∃ η>0, ∃ words : List (List (Fin n)), ∀ o : Point, ∀ {h lo hi : ℝ}, h≠0 → lo<hi →
      (∀ v, lo<v → v<hi → ¬EscapesWithReflectingTips ms ⟨o,(h,v)⟩) →
      ∃ v, lo<v ∧ v<hi ∧ ¬RepeatsWithReflectingTips ms ⟨o,(h,v)⟩ ∧
        ∃ (r : ℕ → Ray) (i : ℕ → Fin n) (t : ℕ → ℝ), r 0=⟨o,(h,v)⟩ ∧
          (∀ j, ClosedFirst ms (r j) (i j) (t j) ∧ r (j+1)=afterHit (r j) (ms (i j)) (t j)) ∧
          ∀ a, ∃ j>a, ∃ word∈words, word≠[] ∧ ClosedFollows ms word (r (a+1)) (r (j+1)) ∧
            (i j=C ∨ i j=D) ∧ (r (j+1)).direction.2 < -(η*length₁ (h,v)) := by
  let height (i : Fin n) : Option ℝ := if i=C then some H else if i=D then some K else none
  have positiveK := positiveH.trans_lt levels
  have shape (i : Fin n) : match height i with
      | some h => base (ms i) h ∧ 0≤h ∧ h≤K
      | none => ∃ p, side (ms i) p 0 := by
    by_cases lower : i=C
    · subst i
      simpa only [height,if_pos rfl] using And.intro near (And.intro positiveH levels.le)
    by_cases upper : i=D
    · subst i
      simpa only [height,if_neg lower,if_pos rfl,if_true] using And.intro far (And.intro positiveK.le le_rfl)
    have tilted : i=P ∨ i=Q := by
      rcases complete i with atP | atQ | onC | onD
      · exact .inl atP
      · exact .inr atQ
      · exact (lower onC).elim
      · exact (upper onD).elim
    simp only [height,if_neg lower,if_neg upper]
    rcases tilted with rfl | rfl
    · exact ⟨p,left⟩
    · exact ⟨q,right⟩
  have different := ObtuseFourReturns.distinct_layout ms P Q C D p q H K levels ordered
    complete left right near far
  obtain ⟨η,positive,words,returns⟩ := finite_words_to_steep_cap ms height positiveK shape different disjoint
  refine ⟨η,positive,words,?_⟩
  intro o h lo hi axis width trapped
  obtain ⟨v,lower,upper,escapeOrTrace⟩ := MirrorReflectingWordSpread.escapes_or_nonperiodic_in_interval
    ms different disjoint o axis width
  obtain ⟨aperiodic,r,i,t,initial,steps⟩ := escapeOrTrace.resolve_left (trapped v lower upper)
  have moving : (r 0).direction≠(0,0) := by
    rw [initial]
    exact fun zero => axis (congrArg Prod.fst zero)
  refine ⟨v,lower,upper,aperiodic,r,i,t,initial,steps,?_⟩
  intro a
  obtain ⟨j,after,word,listed,nonempty,path,L,face,_,down⟩ := returns r i t moving steps a
  have horizontal : i j=C ∨ i j=D := by
    by_contra! unsupported
    simp [height,unsupported.1,unsupported.2] at face
  rw [initial] at down
  exact ⟨j,after,word,listed,nonempty,path,horizontal,down⟩

#print axioms steep_upward_frequency
#print axioms uniform_far_corner_pressure
#print axioms uniform_inward_tilts_or_downward_lower
#print axioms uniform_steep_upward_caps
#print axioms finite_words_to_steep_cap
#print axioms trapped_interval_has_nonperiodic_steep_returns

end OMA.S_mo_286155.ObtuseUpwardCapFrequency
