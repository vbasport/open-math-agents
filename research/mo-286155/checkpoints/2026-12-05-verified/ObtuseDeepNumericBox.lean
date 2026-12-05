import ObtuseDeepTraceExample

namespace OMA.S_mo_286155.ObtuseDeepNumericBox

open MirrorEndpointEvents MirrorTipConventions MirrorClearPath MirrorSeparation
open ObtuseWedgePhase TrapezoidBase ObtuseDirectTipAim
open ReflectingBranchCertificate (Face Bounds ContactRange)
open ReflectingItineraryCertificate (signed_advance on_face transverse_iff)

structure Ball where
  center : ℚ
  radius : ℚ

def Ball.Contains (a : Ball) (x : ℝ) : Prop :=
  |x-(a.center:ℝ)|≤(a.radius:ℝ)

def Ball.const (q : ℚ) : Ball := ⟨q,0⟩
def Ball.add (a b : Ball) : Ball := ⟨a.center+b.center,a.radius+b.radius⟩
def Ball.neg (a : Ball) : Ball := ⟨-a.center,a.radius⟩
def Ball.sub (a b : Ball) : Ball := a.add b.neg
def Ball.scale (a : Ball) (q : ℚ) : Ball := ⟨q*a.center,|q| * a.radius⟩
def Ball.mul (a b : Ball) : Ball :=
  ⟨a.center*b.center, (|a.center|+a.radius)*b.radius+|b.center| * a.radius⟩

private theorem Ball.const_contains (q : ℚ) : (Ball.const q).Contains (q:ℝ) := by
  simp [Ball.const,Ball.Contains]

private theorem Ball.add_contains {a b : Ball} {x y : ℝ}
    (hx : a.Contains x) (hy : b.Contains y) : (a.add b).Contains (x+y) := by
  dsimp [Ball.Contains,Ball.add] at *
  push_cast
  rw [show x+y-((a.center:ℝ)+(b.center:ℝ))=(x-a.center)+(y-b.center) by ring]
  exact (abs_add_le _ _).trans (add_le_add hx hy)

private theorem Ball.neg_contains {a : Ball} {x : ℝ} (hx : a.Contains x) :
    a.neg.Contains (-x) := by
  dsimp [Ball.Contains,Ball.neg] at *
  push_cast
  rw [show -x-(-(a.center:ℝ))= -(x-a.center) by ring,abs_neg]
  exact hx

private theorem Ball.sub_contains {a b : Ball} {x y : ℝ}
    (hx : a.Contains x) (hy : b.Contains y) : (a.sub b).Contains (x-y) := by
  simpa only [sub_eq_add_neg,Ball.sub] using Ball.add_contains hx (Ball.neg_contains hy)

private theorem Ball.scale_contains {a : Ball} {x : ℝ}
    (hx : a.Contains x) (q : ℚ) : (a.scale q).Contains ((q:ℝ)*x) := by
  dsimp [Ball.Contains,Ball.scale] at *
  push_cast
  rw [←mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)

private theorem Ball.mul_contains {a b : Ball} {x y : ℝ}
    (hx : a.Contains x) (hy : b.Contains y) : (a.mul b).Contains (x*y) := by
  dsimp [Ball.Contains,Ball.mul] at *
  push_cast
  have size : |x|≤|(a.center:ℝ)|+(a.radius:ℝ) := by
    have triangle := abs_add_le (x-a.center) (a.center:ℝ)
    rw [sub_add_cancel] at triangle
    linarith only [triangle,hx]
  rw [show x*y-(a.center:ℝ)*(b.center:ℝ)=
    x*(y-b.center)+(x-a.center)*(b.center:ℝ) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  rw [mul_comm |(b.center:ℝ)|]
  exact add_le_add (mul_le_mul size hy (abs_nonneg _) ((abs_nonneg x).trans size))
    (mul_le_mul_of_nonneg_right hx (abs_nonneg _))

def Ball.lower (a : Ball) : ℚ := a.center-a.radius
def Ball.upper (a : Ball) : ℚ := a.center+a.radius

private theorem Ball.lower_le {a : Ball} {x : ℝ} (hx : a.Contains x) : (a.lower:ℝ)≤x := by
  dsimp [Ball.Contains,Ball.lower] at *
  push_cast
  linarith only [(abs_le.mp hx).1]

private theorem Ball.le_upper {a : Ball} {x : ℝ} (hx : a.Contains x) : x≤(a.upper:ℝ) := by
  dsimp [Ball.Contains,Ball.upper] at *
  push_cast
  linarith only [(abs_le.mp hx).2]

def Ball.gap (a : Ball) : ℚ := |a.center|-a.radius

private theorem Ball.abs_ge_gap {a : Ball} {x : ℝ} (hx : a.Contains x) : (a.gap:ℝ)≤|x| := by
  dsimp [Ball.Contains,Ball.gap] at *
  push_cast
  have triangle := abs_add_le x ((a.center:ℝ)-x)
  rw [add_sub_cancel,abs_sub_comm] at triangle
  linarith only [triangle,hx]

def Ball.ratio (a b : Ball) : Ball :=
  ⟨a.center/b.center, (a.radius+|a.center/b.center| * b.radius)/b.gap⟩

private theorem Ball.ratio_contains {a b : Ball} {x y : ℝ}
    (hx : a.Contains x) (hy : b.Contains y) (gap : 0<b.gap) :
    (a.ratio b).Contains (x/y) := by
  have positive : 0<(b.gap:ℝ) := by exact_mod_cast gap
  have actual : 0 < |y| := positive.trans_le (Ball.abs_ge_gap hy)
  have yNZ := abs_pos.mp actual
  have center : (b.center:ℝ)≠0 := by
    intro zero
    have radius : 0≤(b.radius:ℝ) := (abs_nonneg _).trans hy
    dsimp [Ball.gap] at positive
    push_cast at positive
    rw [zero,abs_zero] at positive
    linarith only [radius,positive]
  let q := (a.center:ℝ)/(b.center:ℝ)
  have qEq : q*(b.center:ℝ)=a.center := div_mul_cancel₀ _ center
  dsimp [Ball.Contains,Ball.ratio] at *
  push_cast
  change |x/y-q|≤_
  rw [show x/y-q=(x-q*y)/y by field_simp,abs_div]
  have bound : |x-q*y|≤(a.radius:ℝ)+|q| * (b.radius:ℝ) := by
    rw [show x-q*y=(x-a.center)-q*(y-b.center) by nlinarith only [qEq]]
    apply (abs_sub _ _).trans
    rw [abs_mul]
    exact add_le_add hx (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
  exact (div_le_div_of_nonneg_right bound actual.le).trans
    (div_le_div_of_nonneg_left ((abs_nonneg _).trans bound) positive (Ball.abs_ge_gap hy))

private def precision : ℚ := 10^30

def Ball.round (a : Ball) : Ball :=
  ⟨((a.center*precision).floor:ℚ)/precision,
   ((a.radius*precision).ceil:ℚ)/precision+1/precision⟩

private theorem Ball.round_contains {a : Ball} {x : ℝ} (hx : a.Contains x) :
    a.round.Contains x := by
  have positive : (0:ℝ)<(precision:ℝ) := by norm_num [precision]
  have low : (((a.center*precision).floor:ℤ):ℝ)≤(a.center:ℝ)*(precision:ℝ) := by
    exact_mod_cast Rat.floor_le (a.center*precision)
  have hi : (a.center:ℝ)*(precision:ℝ)<(((a.center*precision).floor:ℤ):ℝ)+1 := by
    exact_mod_cast Rat.lt_floor_add_one (a.center*precision)
  have wide : (a.radius:ℝ)*(precision:ℝ)≤(((a.radius*precision).ceil:ℤ):ℝ) := by
    exact_mod_cast (Rat.le_ceil (x := a.radius*precision))
  have roundedLo := (div_le_iff₀ positive).mpr low
  have roundedHi : (a.center:ℝ)-(((a.center*precision).floor:ℤ):ℝ)/(precision:ℝ)≤1/(precision:ℝ) := by
    apply (le_div_iff₀ positive).mpr
    rw [sub_mul,div_mul_cancel₀ _ positive.ne']
    linarith only [hi]
  have roundedRad := (le_div_iff₀ positive).mpr wide
  dsimp [Ball.Contains,Ball.round] at *
  push_cast
  rw [show x-(((a.center*precision).floor:ℤ):ℝ)/(precision:ℝ)=
    (x-a.center)+((a.center:ℝ)-(((a.center*precision).floor:ℤ):ℝ)/(precision:ℝ)) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_of_nonneg (sub_nonneg.mpr roundedLo)]
  linarith only [hx,roundedHi,roundedRad]

abbrev BoxPoint := Ball × Ball
abbrev BoxPoint.Contains (b : BoxPoint) (p : Point) : Prop :=
  b.1.Contains p.1 ∧ b.2.Contains p.2

structure BoxRay where
  origin : BoxPoint
  direction : BoxPoint

def BoxRay.Contains (b : BoxRay) (r : Ray) : Prop :=
  b.origin.Contains r.origin ∧ b.direction.Contains r.direction

def BoxRay.advance (b : BoxRay) (t : Ball) : BoxPoint :=
  (b.origin.1.add (t.mul b.direction.1),b.origin.2.add (t.mul b.direction.2))

private theorem BoxRay.advance_contains {b : BoxRay} {r : Ray} (hr : b.Contains r) {t : Ball} {s : ℝ}
    (hs : t.Contains s) : (b.advance t).Contains (OMA.S_mo_286155.advance r.origin r.direction s) :=
  ⟨Ball.add_contains hr.1.1 (Ball.mul_contains hs hr.2.1),
    Ball.add_contains hr.1.2 (Ball.mul_contains hs hr.2.2)⟩

def supportSigned (face : Face) (p : BoxPoint) : Ball :=
  match face with
  | .tilt k => p.1.sub (p.2.scale k)
  | .flat h => p.2.sub (Ball.const h)

def supportRate (face : Face) (p : BoxPoint) : Ball :=
  match face with
  | .tilt k => p.1.sub (p.2.scale k)
  | .flat _ => p.2

def supportCoord (face : Face) (p : BoxPoint) : Ball :=
  match face with
  | .tilt _ => p.2
  | .flat _ => p.1

private theorem signed_contains (f : Face) {b : BoxPoint} {p : Point} (hp : b.Contains p) :
    (supportSigned f b).Contains (f.signedReal p) := by
  cases f with
  | tilt k => exact Ball.sub_contains hp.1 (Ball.scale_contains hp.2 k)
  | flat h => exact Ball.sub_contains hp.2 (Ball.const_contains h)

private theorem rate_contains (f : Face) {b : BoxPoint} {p : Point} (hp : b.Contains p) :
    (supportRate f b).Contains (f.rateReal p) := by
  cases f with
  | tilt k => exact Ball.sub_contains hp.1 (Ball.scale_contains hp.2 k)
  | flat _ => exact hp.2

private theorem coord_contains (f : Face) {b : BoxPoint} {p : Point} (hp : b.Contains p) :
    (supportCoord f b).Contains (f.coordReal p) := by
  cases f
  · exact hp.2
  · exact hp.1

def timeBox (f : Face) (b : BoxRay) : Ball :=
  (supportSigned f b.origin).neg.ratio (supportRate f b.direction)

noncomputable def contactTime (f : Face) (r : Ray) : ℝ :=
  -f.signedReal r.origin/f.rateReal r.direction

private theorem time_contains (f : Face) {b : BoxRay} {r : Ray} (hr : b.Contains r)
    (gap : 0<(supportRate f b.direction).gap) :
    (timeBox f b).Contains (contactTime f r) :=
  Ball.ratio_contains (Ball.neg_contains (signed_contains f hr.1)) (rate_contains f hr.2) gap

def supportTurn (f : Face) (v : BoxPoint) : BoxPoint :=
  match f with
  | .tilt k =>
    let a := (k*k-1)/(1+k*k)
    let b := 2*k/(1+k*k)
    ((v.1.scale a).add (v.2.scale b),(v.1.scale b).sub (v.2.scale a))
  | .flat _ => (v.1,v.2.neg)

private theorem turn_contains {f : Face} {b : BoxPoint} {v : Point} {m : Mirror}
    (line : f.fits m) (hv : b.Contains v) : (supportTurn f b).Contains (reflected m v) := by
  cases f with
  | tilt k =>
    rw [show reflected m v=AcuteCapRates.turn (k:ℝ) v.1 v.2 from AcuteCapRates.reflection line _ _]
    have eq := (AcuteCapRates.denom_pos (k:ℝ)).ne'
    have x := Ball.add_contains (Ball.scale_contains hv.1 ((k*k-1)/(1+k*k)))
      (Ball.scale_contains hv.2 (2*k/(1+k*k)))
    have y := Ball.sub_contains (Ball.scale_contains hv.1 (2*k/(1+k*k)))
      (Ball.scale_contains hv.2 ((k*k-1)/(1+k*k)))
    simp only [Rat.cast_div,Rat.cast_mul,Rat.cast_sub,Rat.cast_add,Rat.cast_one,Rat.cast_ofNat] at x y
    have first : (AcuteCapRates.turn (k:ℝ) v.1 v.2).1=
        ((k:ℝ)*k-1)/(1+(k:ℝ)*k)*v.1+2*(k:ℝ)/(1+(k:ℝ)*k)*v.2 := by
      dsimp [AcuteCapRates.turn,AcuteCapRates.kick]
      field_simp
      ring
    have second : (AcuteCapRates.turn (k:ℝ) v.1 v.2).2=
        2*(k:ℝ)/(1+(k:ℝ)*k)*v.1-((k:ℝ)*k-1)/(1+(k:ℝ)*k)*v.2 := by
      dsimp [AcuteCapRates.turn,AcuteCapRates.kick]
      field_simp
      ring
    constructor
    · exact first.symm ▸ x
    · exact second.symm ▸ y
  | flat h =>
    rw [show reflected m v=(v.1,-v.2) from reflected_base line _ _]
    exact ⟨hv.1,Ball.neg_contains hv.2⟩

def snap (f : Face) (p : BoxPoint) : BoxPoint :=
  match f with
  | .tilt k => (p.2.scale k,p.2)
  | .flat h => (p.1,Ball.const h)

private theorem snap_contains {f : Face} {b : BoxPoint} {p : Point} (hp : b.Contains p)
    (onLine : f.signedReal p=0) : (snap f b).Contains p := by
  cases f with
  | tilt k =>
    have x : p.1=(k:ℝ)*p.2 := sub_eq_zero.mp onLine
    exact ⟨x.symm ▸ Ball.scale_contains hp.2 k,hp.2⟩
  | flat h =>
    have y : p.2=(h:ℝ) := sub_eq_zero.mp onLine
    exact ⟨hp.1,y.symm ▸ Ball.const_contains h⟩

def BoxPoint.round (p : BoxPoint) : BoxPoint := (p.1.round,p.2.round)

private theorem BoxPoint.round_contains {b : BoxPoint} {p : Point} (hp : b.Contains p) :
    b.round.Contains p := ⟨Ball.round_contains hp.1,Ball.round_contains hp.2⟩

def bounceBox (f : Face) (r : BoxRay) : BoxRay :=
  ⟨snap f (r.advance (timeBox f r)).round,(supportTurn f r.direction).round⟩

private theorem ray_on_support {f : Face} {r : Ray} (nz : f.rateReal r.direction≠0) :
    f.signedReal (advance r.origin r.direction (contactTime f r))=0 := by
  rw [signed_advance,contactTime,div_mul_cancel₀ _ nz,add_neg_cancel]

private theorem bounce_contains {f : Face} {b : BoxRay} {r : Ray} {m : Mirror}
    (line : f.fits m) (hr : b.Contains r) (gap : 0<(supportRate f b.direction).gap) :
    (bounceBox f b).Contains (afterHit r m (contactTime f r)) := by
  have pg : (0:ℝ)<((supportRate f b.direction).gap:ℝ) := by exact_mod_cast gap
  have across := abs_pos.mp (pg.trans_le (Ball.abs_ge_gap (rate_contains f hr.2)))
  exact ⟨snap_contains (BoxPoint.round_contains (BoxRay.advance_contains hr (time_contains f hr gap)))
    (ray_on_support across),BoxPoint.round_contains (turn_contains line hr.2)⟩

def missesRange (b : Bounds) (z : Ball) : Bool :=
  b.low.any (fun lo => decide (z.upper<lo)) || b.high.any (fun hi => decide (hi<z.lower))

private theorem missesRange_sound {b : Bounds} {z : Ball} {x : ℝ}
    (hx : z.Contains x) (outside : missesRange b z=true) : ¬b.containsReal x := by
  intro contains
  simp only [missesRange,Bool.or_eq_true] at outside
  rcases outside with low | high
  · cases found : b.low with
    | none => simp [found] at low
    | some a =>
      have bound : z.upper<a := of_decide_eq_true (by simpa only [found,Option.any_some] using low)
      have realBound : (z.upper:ℝ)<(a:ℝ) := by exact_mod_cast bound
      exact (contains.1 a found).not_gt ((Ball.le_upper hx).trans_lt realBound)
  · cases found : b.high with
    | none => simp [found] at high
    | some a =>
      have bound : a<z.lower := of_decide_eq_true (by simpa only [found,Option.any_some] using high)
      have realBound : (a:ℝ)<(z.lower:ℝ) := by exact_mod_cast bound
      exact (contains.2 a found).not_gt (realBound.trans_le (Ball.lower_le hx))

def clearsBefore (c : ContactRange) (b : BoxRay) (target : Ball) : Bool :=
  let t := timeBox c.face b
  let pos := supportCoord c.face (b.advance t)
  decide (0<(supportRate c.face b.direction).gap) &&
    (decide (t.upper≤0) || decide (target.upper<t.lower) || missesRange c.possible pos)

private theorem contact_time_eq {f : Face} {r : Ray} {m : Mirror} {t : ℝ}
    (line : f.fits m) (hit : ClosedContact r m t) : t=contactTime f r := by
  have onLine := on_face line hit.2.1
  rw [signed_advance] at onLine
  exact (eq_div_iff ((transverse_iff line).mp hit.2.2)).mpr (by linarith only [onLine])

private theorem clearsBefore_sound {c : ContactRange} {m : Mirror} {b : BoxRay}
    {r : Ray} {t s : ℝ} {target : Ball} (line : c.face.fits m)
    (limits : ∀ z∈m.closedSegment, c.possible.containsReal (c.face.coordReal z)) (hr : b.Contains r)
    (hs : target.Contains s) (checked : clearsBefore c b target=true) (early : t<s) :
    ¬ClosedContact r m t := by
  intro hit
  simp only [clearsBefore,Bool.and_eq_true,Bool.or_eq_true] at checked
  have time := contact_time_eq line hit
  have tr := time_contains c.face hr (of_decide_eq_true checked.1)
  rw [←time] at tr
  rcases checked.2 with (past | later) | missed
  · have noTime : ((timeBox c.face b).upper:ℝ)≤0 := by
      exact_mod_cast (of_decide_eq_true past : (timeBox c.face b).upper≤0)
    exact hit.1.not_ge ((Ball.le_upper tr).trans noTime)
  · have ordered : (target.upper:ℝ)<((timeBox c.face b).lower:ℝ) := by
      exact_mod_cast (of_decide_eq_true later : target.upper<(timeBox c.face b).lower)
    exact early.not_gt ((Ball.le_upper hs).trans_lt (ordered.trans_le (Ball.lower_le tr)))
  · have pos := coord_contains c.face (BoxRay.advance_contains hr tr)
    exact missesRange_sound pos missed (limits _ hit.2.1)

def interiorCheck (c : ContactRange) (b : BoxRay) : Bool :=
  let t := timeBox c.face b
  let z := supportCoord c.face (b.advance t)
  decide (0<(supportRate c.face b.direction).gap ∧ 0<t.lower) &&
    c.required.any (fun (lo,hi) => decide (lo<z.lower ∧ z.upper<hi))

private theorem interiorCheck_sound {c : ContactRange} {m : Mirror} {b : BoxRay} {r : Ray}
    (fits : c.Fits m) (hr : b.Contains r) (checked : interiorCheck c b=true) :
    Hit r m (contactTime c.face r) := by
  simp only [interiorCheck,Bool.and_eq_true] at checked
  obtain ⟨tests,limits⟩ := checked
  obtain ⟨gap,positive⟩ := of_decide_eq_true tests
  have tr := time_contains c.face hr gap
  have cross : c.face.rateReal r.direction≠0 := abs_pos.mp (by
    have g : (0:ℝ)<((supportRate c.face b.direction).gap:ℝ) := by exact_mod_cast gap
    exact g.trans_le (Ball.abs_ge_gap (rate_contains c.face hr.2)))
  have timePos : (0:ℝ)<contactTime c.face r := by
    have bound : (0:ℝ)<((timeBox c.face b).lower:ℝ) := by exact_mod_cast positive
    exact bound.trans_le (Ball.lower_le tr)
  let z := advance r.origin r.direction (contactTime c.face r)
  have onLine : c.face.signedReal z=0 := ray_on_support cross
  have coord := coord_contains c.face (BoxRay.advance_contains hr tr)
  cases found : c.required with
  | none => simp [found] at limits
  | some interval =>
    obtain ⟨lo,hi⟩ := interval
    change c.required.any _ = true at limits
    rw [found] at limits
    let cb := supportCoord c.face (b.advance (timeBox c.face b))
    obtain ⟨cl,ch⟩ : lo<cb.lower ∧ cb.upper<hi := of_decide_eq_true limits
    have l : (lo:ℝ)<c.face.coordReal z := by
      have clR : (lo:ℝ)<(cb.lower:ℝ) := by exact_mod_cast cl
      exact clR.trans_le (Ball.lower_le coord)
    have h : c.face.coordReal z<(hi:ℝ) := by
      have chR : (cb.upper:ℝ)<(hi:ℝ) := by exact_mod_cast ch
      exact (Ball.le_upper coord).trans_lt chR
    have closed : ClosedContact r m (contactTime c.face r) :=
      ⟨timePos,fits.coverage found z onLine l.le h.le,(transverse_iff fits.line).mpr cross⟩
    have ordered : lo≤hi := by exact_mod_cast l.le.trans h.le
    obtain ⟨loEnd,hiEnd⟩ := ObtuseDeepTraceExample.covered_endpoints fits found ordered
    by_contra skipped
    rcases reaches_endpoint_if_skipped closed skipped with atStart | atEnd
    · change z=m.startPoint at atStart
      rw [atStart] at l h
      rcases le_total (c.face.coordReal m.startPoint) (c.face.coordReal m.endPoint) with order | order
      · exact l.not_ge ((min_eq_left order) ▸ loEnd)
      · exact h.not_ge ((max_eq_left order) ▸ hiEnd)
    · change z=m.endPoint at atEnd
      rw [atEnd] at l h
      rcases le_total (c.face.coordReal m.startPoint) (c.face.coordReal m.endPoint) with order | order
      · exact h.not_ge ((max_eq_right order) ▸ hiEnd)
      · exact l.not_ge ((min_eq_right order) ▸ loEnd)

open MirrorInteriorLeg ObtuseUpperLeftDeparture
open ObtuseDeepTraceExample (ranges word)

def boxRanges (i : Fin 4) : ContactRange :=
  if i=2 then ⟨.flat 1,⟨none,none⟩,some (-7,-27/10)⟩ else ranges i

def belowNear (r : BoxRay) : Bool := decide (r.origin.2.upper≤1)

private theorem belowNear_sound {b : BoxRay} {r : Ray} (hr : b.Contains r)
    (checked : belowNear b=true) : r.origin.2≤1 := by
  have test : (b.origin.2.upper:ℝ)≤1 := by
    exact_mod_cast (of_decide_eq_true checked : b.origin.2.upper≤1)
  exact (Ball.le_upper hr.1.2).trans test

def eastward (previous : Option (Fin 4)) (r : BoxRay) : Bool :=
  decide (previous=some 0 ∧ 0<(supportSigned (.tilt 8) r.origin).lower ∧
    0<r.direction.2.lower ∧ 0<(supportRate (.tilt 8) r.direction).lower)

def checkStep (b : BoxRay) (previous : Option (Fin 4)) (i : Fin 4) : Bool :=
  decide (i≠3) && interiorCheck (boxRanges i) b &&
    belowNear b && belowNear (bounceBox (boxRanges i).face b) &&
    (List.finRange 4).all fun j =>
      decide (j=i ∨ j=3 ∨ some j=previous) || clearsBefore (boxRanges j) b (timeBox (boxRanges i).face b)

def checkRoute : List (Fin 4) → Option (Fin 4) → BoxRay → Bool
  | [],previous,b => eastward previous b
  | i::tail,previous,b => checkStep b previous i &&
    checkRoute tail (some i) (bounceBox (boxRanges i).face b)

private theorem reached_step {ms : Fin 4 → Mirror} {K : ℝ} {r : Ray} {b : BoxRay}
    {previous : Option (Fin 4)} {i : Fin 4}
    (geo : Layout ms (-9) 8 1 K)
    (lines : ∀ j, j≠3 → (boxRanges j).face.fits (ms j))
    (limits : ∀ j, j≠3 → ∀ z∈(ms j).closedSegment,
      (boxRanges j).possible.containsReal ((boxRanges j).face.coordReal z))
    (hr : b.Contains r)
    (onPrev : ∀ j, some j=previous → (boxRanges j).face.signedReal r.origin=0)
    (checked : checkStep b previous i=true) :
    let t := contactTime (boxRanges i).face r
    (∀ j s, s<t → ¬ClosedContact r (ms j) s) ∧
      (bounceBox (boxRanges i).face b).Contains (afterHit r (ms i) t) := by
  simp only [checkStep,Bool.and_eq_true] at checked
  obtain ⟨⟨⟨⟨active,inside⟩,lowStart⟩,lowEnd⟩,competitors⟩ := checked
  have iActive : i≠3 := of_decide_eq_true active
  let f := (boxRanges i).face
  let t := contactTime f r
  have gap : 0<(supportRate f b.direction).gap :=
    (of_decide_eq_true ((Bool.and_eq_true _ _).mp inside).1).1
  have bound := time_contains f hr gap
  have nextBox := bounce_contains (lines i iActive) hr gap
  refine ⟨?_,nextBox⟩
  intro j s earlier hit
  by_cases same : j=i
  · subst j
    exact earlier.ne (contact_time_eq (lines i iActive) hit)
  by_cases far : j=3
  · subst j
    have fromLow := belowNear_sound hr lowStart
    have toLow := belowNear_sound nextBox lowEnd
    have high := level_at_closed_point geo.far hit.2.1
    change (r.origin.2+s*r.direction.2)=K at high
    change r.origin.2+t*r.direction.2≤1 at toLow
    by_cases rises : 0≤r.direction.2
    · have before := mul_le_mul_of_nonneg_right earlier.le rises
      linarith only [high,toLow,before,geo.heights]
    · have before := mul_nonpos_of_nonneg_of_nonpos hit.1.le (le_of_not_ge rises)
      linarith only [high,fromLow,before,geo.heights]
  by_cases prev : some j=previous
  · have eq := contact_time_eq (lines j far) hit
    have zero := onPrev j prev
    rw [contactTime,zero,neg_zero,zero_div] at eq
    exact hit.1.ne' eq
  have guard := List.all_eq_true.mp competitors j (List.mem_finRange j)
  have notExcluded : decide (j=i ∨ j=3 ∨ some j=previous)=false :=
    decide_eq_false (by simp only [same,far,prev,or_self,not_false_eq_true])
  rw [notExcluded,Bool.false_or] at guard
  exact clearsBefore_sound (lines j far) (limits j far) hr bound guard earlier hit

private theorem first_of_step {ms : Fin 4 → Mirror} {K : ℝ} {r : Ray} {b : BoxRay}
    {previous : Option (Fin 4)} {i : Fin 4}
    (geo : Layout ms (-9) 8 1 K)
    (fits : ∀ j, j≠3 → (boxRanges j).Fits (ms j))
    (hr : b.Contains r)
    (onPrev : ∀ j, some j=previous → (boxRanges j).face.signedReal r.origin=0)
    (checked : checkStep b previous i=true) :
    let t := contactTime (boxRanges i).face r
    ClosedFirst ms r i t ∧ Hit r (ms i) t ∧
      (bounceBox (boxRanges i).face b).Contains (afterHit r (ms i) t) := by
  obtain ⟨earlier,nextBox⟩ := reached_step geo (fun j h => (fits j h).line)
    (fun j h => (fits j h).limits) hr onPrev checked
  simp only [checkStep,Bool.and_eq_true] at checked
  obtain ⟨⟨⟨⟨active,inside⟩,_⟩,_⟩,_⟩ := checked
  have interior := interiorCheck_sound (fits i (of_decide_eq_true active)) hr inside
  exact ⟨⟨closed_contact_of_hit interior,earlier⟩,interior,nextBox⟩

private theorem eastward_sound {ms : Fin 4 → Mirror} {K : ℝ} {r : Ray} {b : BoxRay}
    {previous : Option (Fin 4)} (geo : Layout ms (-9) 8 1 K)
    (hr : b.Contains r) (onPrev : ∀ j, some j=previous → (boxRanges j).face.signedReal r.origin=0)
    (checked : eastward previous b=true) :
    EscapesWithReflectingTips ms r ∧ Escapes ms r := by
  obtain ⟨prev,x,y,v⟩ := of_decide_eq_true checked
  have left : 0≤sideValue (-9) r.origin := by
    have zero := onPrev 0 prev.symm
    have zeroLeft : sideValue (-9) r.origin=0 := by
      simpa [boxRanges,ranges,Face.signedReal] using zero
    exact zeroLeft.ge
  have right : 0<sideValue 8 r.origin := by
    have positive : (0:ℝ)<((supportSigned (.tilt 8) b.origin).lower:ℝ) := by exact_mod_cast x
    exact positive.trans_le (Ball.lower_le (signed_contains (.tilt 8) hr.1))
  have up : 0<r.direction.2 := by
    have positive : (0:ℝ)<(b.direction.2.lower:ℝ) := by exact_mod_cast y
    exact positive.trans_le (Ball.lower_le hr.2.2)
  have fast : 8*r.direction.2<r.direction.1 := by
    have positive : (0:ℝ)<((supportRate (.tilt 8) b.direction).lower:ℝ) := by exact_mod_cast v
    have margin := positive.trans_le (Ball.lower_le (rate_contains (.tilt 8) hr.2))
    exact sub_pos.mp margin
  exact both_escape_of_eastward_departure geo (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) left right up fast

theorem checked_route_escapes {ms : Fin 4 → Mirror} {K : ℝ}
    (geo : Layout ms (-9) 8 1 K) (fits : ∀ j, j≠3 → (boxRanges j).Fits (ms j))
    (future : List (Fin 4)) {b : BoxRay} {r : Ray}
    {previous : Option (Fin 4)} (hr : b.Contains r)
    (onPrev : ∀ j, some j=previous → (boxRanges j).face.signedReal r.origin=0)
    (checked : checkRoute future previous b=true) :
    ∃ a, ClearPrefix ms r future a ∧ EscapesWithReflectingTips ms a ∧ Escapes ms a := by
  have extend {initial : Ray} {prior : List (Fin 4)} (path : ClearPrefix ms initial prior r) :
      ∃ a, ClearPrefix ms initial (prior++future) a ∧ EscapesWithReflectingTips ms a ∧ Escapes ms a := by
    induction future generalizing prior b r previous with
    | nil =>
      exact ⟨r,by simpa only [List.append_nil] using path,eastward_sound geo hr onPrev checked⟩
    | cons i tail ih =>
      obtain ⟨step,rest⟩ := (Bool.and_eq_true _ _).mp checked
      obtain ⟨first,inside,next⟩ := first_of_step geo fits hr onPrev step
      let f := (boxRanges i).face
      let t := contactTime f r
      have iActive : i≠3 := of_decide_eq_true (by
        simp only [checkStep,Bool.and_eq_true] at step
        exact step.1.1.1.1)
      have nextPath : ClearPrefix ms initial (prior++[i]) (afterHit r (ms i) t) := by
        refine .next path ⟨inside,fun j s early contact => first.2 j s early (closed_contact_of_hit contact)⟩ ?_
        intro j s pos early across member
        exact first.2 j s early ⟨pos,member,sub_ne_zero.mpr across⟩
      have onNew (j : Fin 4) (now : some j=some i) :
          (boxRanges j).face.signedReal (afterHit r (ms i) t).origin=0 := by
        have eq : j=i := Option.some.inj now
        subst j
        exact on_face (fits i iActive).line first.1.2.1
      simpa only [List.append_assoc,List.singleton_append] using
        ih next onNew rest nextPath
  simpa only [List.nil_append] using extend (show ClearPrefix ms r [] r from .nil)

def launchBox : BoxRay :=
  ⟨(⟨686/125,1/5000⟩,⟨49/50,1/5000⟩),(Ball.const (-69/10),⟨-1,1/5000⟩)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem box_certificate : checkRoute word none launchBox=true := by decide +kernel

/-- The same first twenty-five reflections work while the two source
coordinates and the vertical launch component vary by up to one five
thousandth. The upper mirror can be at any height above one. -/
theorem escape_in_explicit_source_and_angle_box {ms : Fin 4 → Mirror} {K : ℝ}
    (geo : Layout ms (-9) 8 1 K) (fits : ∀ j, j≠3 → (boxRanges j).Fits (ms j))
    (p : Point) (v : ℝ) (x : |p.1-(686/125:ℝ)|≤1/5000) (y : |p.2-(49/50:ℝ)|≤1/5000)
    (angle : |v+1|≤1/5000) :
    ∃ a, ClearPrefix ms ⟨p,(-69/10,v)⟩ word a ∧
      EscapesWithReflectingTips ms ⟨p,(-69/10,v)⟩ ∧ Escapes ms ⟨p,(-69/10,v)⟩ := by
  have enclosed : launchBox.Contains ⟨p,(-69/10,v)⟩ := by
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · simpa [launchBox,Ball.Contains] using x
    · simpa [launchBox,Ball.Contains] using y
    · simp [launchBox,Ball.Contains,Ball.const]
    · simpa [launchBox,Ball.Contains,sub_neg_eq_add] using angle
  obtain ⟨a,path,reflecting,transparent⟩ := checked_route_escapes geo fits word enclosed
    (fun j impossible => (Option.some_ne_none j impossible).elim) box_certificate
  exact ⟨a,path,ObtuseCapTipHandoff.prepend_closed_prefix
    (clear_prefix_follows_with_tips path) reflecting,escape_from_word path.follows transparent⟩

/-- The explicit box applies when the two visited mirrors cover their
stated spans and the right mirror starts at height one hundredth or higher.
Both horizontal mirrors may have any other endpoints. -/
theorem escape_in_explicit_box_of_coverage {ms : Fin 4 → Mirror} {K : ℝ}
    (geo : Layout ms (-9) 8 1 K)
    (leftCovers : ∀ y∈Set.Icc (-1/50:ℝ) (4/5), ((-9)*y,y)∈(ms 0).closedSegment)
    (rightAbove : ∀ z∈(ms 1).closedSegment, (1/100:ℝ)≤z.2)
    (nearCovers : ∀ x∈Set.Icc (-7:ℝ) (-27/10), (x,1)∈(ms 2).closedSegment)
    (p : Point) (v : ℝ) (x : |p.1-(686/125:ℝ)|≤1/5000) (y : |p.2-(49/50:ℝ)|≤1/5000)
    (angle : |v+1|≤1/5000) :
    ∃ a, ClearPrefix ms ⟨p,(-69/10,v)⟩ word a ∧
      EscapesWithReflectingTips ms ⟨p,(-69/10,v)⟩ ∧ Escapes ms ⟨p,(-69/10,v)⟩ := by
  apply escape_in_explicit_source_and_angle_box geo _ p v x y angle
  intro j active
  rcases index_values j with rfl | rfl | rfl | rfl
  · refine ⟨by simpa [boxRanges,ranges,Face.fits] using geo.left,?_,?_⟩
    · simp [boxRanges,ranges,Bounds.containsReal]
    · intro lo hi tag z line after before
      norm_num [boxRanges,ranges] at tag
      obtain ⟨rfl,rfl⟩ := tag
      have point : z=((-9)*z.2,z.2) := Prod.ext
        (sub_eq_zero.mp (by simpa [boxRanges,ranges,Face.signedReal,sideValue] using line)) rfl
      rw [point]
      exact leftCovers z.2 ⟨by simpa [boxRanges,ranges,Face.coordReal,neg_div,one_div] using after,
        by simpa [boxRanges,ranges,Face.coordReal] using before⟩
  · refine ⟨by simpa [boxRanges,ranges,Face.fits] using geo.right,?_,?_⟩
    · intro z member
      simpa [boxRanges,ranges,Bounds.containsReal,Face.coordReal] using rightAbove z member
    · intro lo hi tag
      simp [boxRanges,ranges] at tag
  · refine ⟨by simpa [boxRanges,Face.fits] using geo.near,?_,?_⟩
    · simp [boxRanges,Bounds.containsReal]
    · intro lo hi tag z line after before
      norm_num [boxRanges] at tag
      obtain ⟨rfl,rfl⟩ := tag
      have height : z.2=1 := by simpa [boxRanges,Face.signedReal,sub_eq_zero] using line
      rw [show z=(z.1,1) from Prod.ext rfl height]
      exact nearCovers z.1 ⟨by simpa [boxRanges,Face.coordReal] using after,
        by simpa [boxRanges,Face.coordReal,neg_div] using before⟩
  · exact (active rfl).elim

#print axioms checked_route_escapes
#print axioms escape_in_explicit_source_and_angle_box
#print axioms escape_in_explicit_box_of_coverage

def nearGapCheck (previous : Option (Fin 4)) (b : BoxRay) : Bool :=
  decide (previous=some 0 ∧ 0<b.origin.2.lower ∧ 0<b.direction.2.lower ∧
    0<(supportRate (.tilt (-3)) b.direction).lower ∧
    (supportRate (.tilt 3) b.direction).upper<0)

def gapRoute : List (Fin 4) → Option (Fin 4) → BoxRay → Bool
  | [],_,_ => true
  | i::tail,previous,b =>
    (decide (i≠2) || nearGapCheck previous b) &&
      gapRoute tail (some i) (bounceBox (boxRanges i).face b)

private theorem lower_crossing_only_contact {ms : Fin 4 → Mirror} {K : ℝ} {r : Ray} {b : BoxRay}
    {previous : Option (Fin 4)} (geo : Layout ms (-9) 8 1 K)
    (farOutside : ∀ X∈Set.Icc (-7:ℝ) (-27/10), (X,1)∉(ms 2).reflectingSegment →
      ∀ z∈(ms 3).closedSegment, z.1<X-3*(K-1) ∨ X+3*(K-1)<z.1)
    (hr : b.Contains r) (onPrev : ∀ j, some j=previous → (boxRanges j).face.signedReal r.origin=0)
    (interior : interiorCheck (boxRanges 2) b=true) (checked : nearGapCheck previous b=true) :
    let t := contactTime (.flat 1) r
    0<t ∧ 0<r.direction.2 ∧
      (advance r.origin r.direction t∉(ms 2).reflectingSegment →
        ∀ j s, ClosedContact r (ms j) s → j=2 ∧ s=t) := by
  obtain ⟨prev,height,up,lower,upper⟩ := of_decide_eq_true checked
  have fromLeft0 := onPrev 0 prev.symm
  have fromLeft : r.origin.1=(-9)*r.origin.2 := sub_eq_zero.mp (by
    simpa [boxRanges,ranges,Face.signedReal,sideValue] using fromLeft0)
  have y0 : 0<r.origin.2 := by
    have h : (0:ℝ)<(b.origin.2.lower:ℝ) := by exact_mod_cast height
    exact h.trans_le (Ball.lower_le hr.1.2)
  have dy : 0<r.direction.2 := by
    have h : (0:ℝ)<(b.direction.2.lower:ℝ) := by exact_mod_cast up
    exact h.trans_le (Ball.lower_le hr.2.2)
  have slowLeft : (-3)*r.direction.2<r.direction.1 := sub_pos.mp (by
    have h : (0:ℝ)<((supportRate (.tilt (-3)) b.direction).lower:ℝ) := by exact_mod_cast lower
    simpa [Face.rateReal,sideValue] using h.trans_le (Ball.lower_le (rate_contains (.tilt (-3)) hr.2)))
  have slowRight : r.direction.1<3*r.direction.2 := sub_neg.mp (by
    have h : ((supportRate (.tilt 3) b.direction).upper:ℝ)<0 := by exact_mod_cast upper
    exact (Ball.le_upper (rate_contains (.tilt 3) hr.2)).trans_lt h)
  let t := contactTime (.flat 1) r
  let z := advance r.origin r.direction t
  have hOne : z.2=1 := by
    have line := ray_on_support (f := .flat 1) (r := r) dy.ne'
    simpa [z,t,Face.signedReal,sub_eq_zero] using line
  have tPos : 0<t := by
    simp only [interiorCheck,Bool.and_eq_true] at interior
    obtain ⟨gap,time⟩ := of_decide_eq_true interior.1
    have test : (0:ℝ)<((timeBox (.flat 1) b).lower:ℝ) := by exact_mod_cast time
    exact test.trans_le (Ball.lower_le (time_contains (.flat 1) hr gap))
  have landingBounds : (-7:ℝ)≤z.1 ∧ z.1≤ -27/10 := by
    simp only [interiorCheck,Bool.and_eq_true] at interior
    obtain ⟨gap,_⟩ := of_decide_eq_true interior.1
    have zBox := BoxRay.advance_contains hr (time_contains (.flat 1) hr gap)
    have limits : (-7:ℚ)<(b.advance (timeBox (.flat 1) b)).1.lower ∧
        (b.advance (timeBox (.flat 1) b)).1.upper < -27/10 := by
      apply of_decide_eq_true
      simpa [boxRanges,supportCoord] using interior.2
    have lo : (-7:ℝ)<((b.advance (timeBox (.flat 1) b)).1.lower:ℝ) := by exact_mod_cast limits.1
    have hi : ((b.advance (timeBox (.flat 1) b)).1.upper:ℝ)< -27/10 := by exact_mod_cast limits.2
    exact ⟨lo.le.trans (Ball.lower_le zBox.1),(Ball.le_upper zBox.1).trans hi.le⟩
  refine ⟨tPos,dy,?_⟩
  intro misses j s hit
  rcases index_values j with rfl | rfl | rfl | rfl
  · have line := side_at_closed_point geo.left hit.2.1
    have strict : 0<s*(r.direction.1+9*r.direction.2) :=
      mul_pos hit.1 (by linarith only [slowLeft,dy])
    dsimp only [sideValue,advance] at line
    nlinarith only [line,fromLeft,strict]
  · have line := side_at_closed_point geo.right hit.2.1
    have strict : s*(r.direction.1-8*r.direction.2)<0 :=
      mul_neg_of_pos_of_neg hit.1 (by linarith only [slowRight,dy])
    dsimp only [sideValue,advance] at line
    nlinarith only [line,fromLeft,strict,y0]
  · have line : (Face.flat 1).fits (ms 2) := by simpa [Face.fits] using geo.near
    have same := contact_time_eq line hit
    exact ⟨rfl,same⟩
  · have high := level_at_closed_point geo.far hit.2.1
    have heightDiff : (s-t)*r.direction.2=K-1 := by
      change r.origin.2+s*r.direction.2=K at high
      change r.origin.2+t*r.direction.2=1 at hOne
      linarith only [high,hOne,show (s-t)*r.direction.2=
        s*r.direction.2-t*r.direction.2 by ring]
    have dt : 0<s-t := pos_of_mul_pos_left
      (by rw [heightDiff]; exact sub_pos.mpr geo.heights) dy.le
    have stateX : (advance r.origin r.direction s).1=z.1+(s-t)*r.direction.1 := by
      dsimp only [advance,z]
      ring
    have lowerX := mul_le_mul_of_nonneg_left slowLeft.le dt.le
    have upperX := mul_le_mul_of_nonneg_left slowRight.le dt.le
    have absent : (z.1,1)∉(ms 2).reflectingSegment := by
      have shape : z=(z.1,1) := Prod.ext rfl hOne
      rw [←shape]
      exact misses
    rcases farOutside z.1 landingBounds absent _ hit.2.1 with tooFarLeft | tooFarRight
    · nlinarith only [tooFarLeft,stateX,lowerX,heightDiff]
    · nlinarith only [tooFarRight,stateX,upperX,heightDiff]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap_certificate : gapRoute word none launchBox=true := by decide +kernel

private theorem checked_gap_route {ms : Fin 4 → Mirror} {K : ℝ}
    (geo : Layout ms (-9) 8 1 K)
    (fits : ∀ j, j≠2 → j≠3 → (boxRanges j).Fits (ms j))
    (farOutside : ∀ X∈Set.Icc (-7:ℝ) (-27/10), (X,1)∉(ms 2).reflectingSegment →
      ∀ z∈(ms 3).closedSegment, z.1<X-3*(K-1) ∨ X+3*(K-1)<z.1)
    (future : List (Fin 4)) {b : BoxRay} {r : Ray}
    {previous : Option (Fin 4)} (hr : b.Contains r)
    (onPrev : ∀ j, some j=previous → (boxRanges j).face.signedReal r.origin=0)
    (checked : checkRoute future previous b=true) (safe : gapRoute future previous b=true) :
    EscapesWithReflectingTips ms r ∧ Escapes ms r := by
  have lines (j : Fin 4) (active : j≠3) : (boxRanges j).face.fits (ms j) := by
    by_cases lower : j=2
    · subst j
      simpa [boxRanges,Face.fits] using geo.near
    · exact (fits j lower active).line
  have limits (j : Fin 4) (active : j≠3) (z : Point) (hit : z∈(ms j).closedSegment) :
      (boxRanges j).possible.containsReal ((boxRanges j).face.coordReal z) := by
    by_cases lower : j=2
    · subst j
      simp [boxRanges,Bounds.containsReal]
    · exact (fits j lower active).limits z hit
  induction future generalizing r b previous with
  | nil => exact eastward_sound geo hr onPrev checked
  | cons i tail ih =>
    obtain ⟨step,rest⟩ := (Bool.and_eq_true _ _).mp checked
    obtain ⟨gapSafe,restSafe⟩ := (Bool.and_eq_true _ _).mp safe
    obtain ⟨earlier,next⟩ := reached_step geo lines limits hr onPrev step
    let f := (boxRanges i).face
    let t := contactTime f r
    simp only [checkStep,Bool.and_eq_true] at step
    have active : i≠3 := of_decide_eq_true step.1.1.1.1
    have mark (hit : ClosedContact r (ms i) t) :
        ∀ j, some j=some i → (boxRanges j).face.signedReal (afterHit r (ms i) t).origin=0 := by
      intro j eq
      have same : j=i := Option.some.inj eq
      subst j
      exact on_face (lines i active) hit.2.1
    have continuing (hit : ClosedContact r (ms i) t) :
        EscapesWithReflectingTips ms (afterHit r (ms i) t) ∧ Escapes ms (afterHit r (ms i) t) :=
      ih next (mark hit) rest restSafe
    by_cases lower : i=2
    · subst i
      have nearSafe : nearGapCheck previous b=true := by simpa using gapSafe
      obtain ⟨positive,up,only⟩ :=
        lower_crossing_only_contact geo farOutside hr onPrev step.1.1.1.2 nearSafe
      have eq : contactTime (.flat 1) r=t := by rfl
      have unique (miss : advance r.origin r.direction t∉(ms 2).reflectingSegment)
          (j : Fin 4) (s : ℝ) (hit : ClosedContact r (ms j) s) : j=2 ∧ s=t := by
        rw [←eq]
        exact only (eq.symm ▸ miss) j s hit
      have moving : r.direction≠(0,0) := fun zero => up.ne' (congrArg Prod.snd zero)
      have cross : (boxRanges 2).face.rateReal r.direction≠0 := by
        simpa [boxRanges,Face.rateReal] using up.ne'
      have reflectAtLower (member : advance r.origin r.direction t∈(ms 2).reflectingSegment) :
          Hit r (ms 2) t :=
        ⟨eq ▸ positive,member,sub_ne_zero.mp ((transverse_iff (lines 2 (by decide))).mpr cross)⟩
      constructor
      · by_cases hit : ClosedContact r (ms 2) t
        · exact ObtuseCapTipHandoff.prepend_closed_prefix (.hit ⟨hit,earlier⟩ (.nil _))
            (continuing hit).1
        · refine ⟨[],r,.nil _,moving,?_⟩
          have absent : advance r.origin r.direction t∉(ms 2).reflectingSegment :=
            fun member => hit (closed_contact_of_hit (reflectAtLower member))
          intro j s contact
          obtain ⟨rfl,rfl⟩ := unique absent j s contact
          exact hit contact
      · by_cases hit : Hit r (ms 2) t
        · exact .bounce r 2 t hit (fun j s early contact => earlier j s early (closed_contact_of_hit contact))
            (continuing (closed_contact_of_hit hit)).2
        · apply Escapes.free r moving
          have absent : advance r.origin r.direction t∉(ms 2).reflectingSegment :=
            fun member => hit (reflectAtLower member)
          intro j s contact
          obtain ⟨rfl,rfl⟩ := unique absent j s (closed_contact_of_hit contact)
          exact hit contact
    · have hit := interiorCheck_sound (fits i lower active) hr step.1.1.1.2
      have closed := closed_contact_of_hit hit
      exact ⟨ObtuseCapTipHandoff.prepend_closed_prefix (.hit ⟨closed,earlier⟩ (.nil _))
        (continuing closed).1,.bounce r i t hit
        (fun j s early contact => earlier j s early (closed_contact_of_hit contact)) (continuing closed).2⟩

/-- Any certified lower reflection that would be skipped must have a
clear continuation past the upper mirror. The stated projection guard
ensures this for every gap in the lower landing span. -/
theorem escape_in_box_of_lower_gap_clearance {ms : Fin 4 → Mirror} {K : ℝ}
    (geo : Layout ms (-9) 8 1 K) (fits : ∀ j, j≠2 → j≠3 → (boxRanges j).Fits (ms j))
    (farOutside : ∀ X∈Set.Icc (-7:ℝ) (-27/10), (X,1)∉(ms 2).reflectingSegment →
      ∀ z∈(ms 3).closedSegment, z.1<X-3*(K-1) ∨ X+3*(K-1)<z.1)
    (p : Point) (v : ℝ) (x : |p.1-(686/125:ℝ)|≤1/5000) (y : |p.2-(49/50:ℝ)|≤1/5000)
    (angle : |v+1|≤1/5000) :
    EscapesWithReflectingTips ms ⟨p,(-69/10,v)⟩ ∧ Escapes ms ⟨p,(-69/10,v)⟩ := by
  have enclosed : launchBox.Contains ⟨p,(-69/10,v)⟩ := by
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · simpa [launchBox,Ball.Contains] using x
    · simpa [launchBox,Ball.Contains] using y
    · simp [launchBox,Ball.Contains,Ball.const]
    · simpa [launchBox,Ball.Contains,sub_neg_eq_add] using angle
  exact checked_gap_route geo fits farOutside word enclosed
    (fun j impossible => (Option.some_ne_none j impossible).elim) box_certificate gap_certificate

/-- If the upper mirror misses the band of projected lower landings,
the lower mirror may have arbitrary endpoints. -/
theorem escape_with_unrestricted_lower_span {ms : Fin 4 → Mirror} {K : ℝ}
    (geo : Layout ms (-9) 8 1 K) (fits : ∀ j, j≠2 → j≠3 → (boxRanges j).Fits (ms j))
    (farOutside : ∀ z∈(ms 3).closedSegment,
      z.1 < -7-3*(K-1) ∨ -27/10+3*(K-1)<z.1)
    (p : Point) (v : ℝ) (x : |p.1-(686/125:ℝ)|≤1/5000) (y : |p.2-(49/50:ℝ)|≤1/5000)
    (angle : |v+1|≤1/5000) :
    EscapesWithReflectingTips ms ⟨p,(-69/10,v)⟩ ∧ Escapes ms ⟨p,(-69/10,v)⟩ := by
  apply escape_in_box_of_lower_gap_clearance geo fits _ p v x y angle
  intro X bounds _ z member
  rcases farOutside z member with left | right
  · exact .inl (left.trans_le (sub_le_sub_right bounds.1 _))
  · exact .inr (by linarith only [bounds.2,right])

#print axioms lower_crossing_only_contact
#print axioms checked_gap_route
#print axioms escape_in_box_of_lower_gap_clearance
#print axioms escape_with_unrestricted_lower_span

def capSeparation : ℚ := 1/1000000

private def capHeights : Ball := ⟨1+capSeparation/2,capSeparation/2⟩

private def fromLeft (b : BoxRay) : BoxRay := bounceBox (.tilt (-9)) b
private def nearLanding (b : BoxRay) : Ball := (b.advance (timeBox (.flat 1) b)).1

private def fromEitherCap (b : BoxRay) : BoxRay :=
  let time := (capHeights.sub b.origin.2).ratio b.direction.2
  ⟨((b.advance time).1.round,capHeights),(b.direction.1.round,b.direction.2.neg.round)⟩

private def leftStep (b : BoxRay) : Bool :=
  interiorCheck (boxRanges 0) b && clearsBefore (boxRanges 1) b (timeBox (.tilt (-9)) b)

private def riseCheck (b : BoxRay) : Bool :=
  nearGapCheck (some 0) b && decide (b.origin.2.upper<1)

private def alternatingChecks : ℕ → BoxRay → Bool
  | 0,b => leftStep b && eastward (some 0) (fromLeft b)
  | n+1,b => leftStep b && riseCheck (fromLeft b) && alternatingChecks n (fromEitherCap (fromLeft b))

/-- Bands enclosing both crossings of the lower support around
each possible upper reflection. -/
private def crossingBands : ℕ → BoxRay → List (ℚ × ℚ)
  | 0,_ => []
  | n+1,b =>
    let r := fromLeft b
    let x := nearLanding r
    (x.lower-6*capSeparation,x.upper+6*capSeparation)::crossingBands n (fromEitherCap r)

def lowerCrossingBands : List (ℚ × ℚ) := crossingBands 12 launchBox

private def EndpointsAway (m : Mirror) (band : ℚ × ℚ) : Prop :=
  (∀ x, x=m.startPoint.1 ∨ x=m.endPoint.1 → x<(band.1:ℝ) ∨ (band.2:ℝ)<x)

private def CapsClear (ms : Fin 4 → Mirror) (r : Ray) : Prop :=
  ∀ j, j=2 ∨ j=3 → ∀ t, ¬ClosedContact r (ms j) t

private theorem low_descent_clears_caps {ms : Fin 4 → Mirror} {K : ℝ} {r : Ray}
    (geo : Layout ms (-9) 8 1 K) (low : r.origin.2≤1) (down : r.direction.2<0) :
    CapsClear ms r := by
  intro j cap t hit
  have lower : 1≤(advance r.origin r.direction t).2 := by
    rcases cap with rfl | rfl
    · rw [level_at_closed_point geo.near hit.2.1]
    · rw [level_at_closed_point geo.far hit.2.1]
      exact geo.heights.le
  have descends := mul_neg_of_pos_of_neg hit.1 down
  dsimp only [advance] at lower
  linarith only [low,lower,descends]

private theorem checked_left_hit {ms : Fin 4 → Mirror} {r : Ray} {b : BoxRay}
    (fitsLeft : (boxRanges 0).Fits (ms 0)) (fitsRight : (boxRanges 1).Fits (ms 1))
    (hr : b.Contains r) (capsClear : CapsClear ms r) (checked : leftStep b=true) :
    let t := contactTime (.tilt (-9)) r
    ClosedFirst ms r 0 t ∧ Hit r (ms 0) t ∧
      (fromLeft b).Contains (afterHit r (ms 0) t) := by
  obtain ⟨interior,right⟩ := (Bool.and_eq_true _ _).mp checked
  have inside := interiorCheck_sound fitsLeft hr interior
  have targetGap : 0<(supportRate (.tilt (-9)) b.direction).gap :=
    (of_decide_eq_true ((Bool.and_eq_true _ _).mp interior).1).1
  have time := time_contains (.tilt (-9)) hr targetGap
  have next := bounce_contains fitsLeft.line hr targetGap
  refine ⟨⟨closed_contact_of_hit inside,?_⟩,inside,next⟩
  intro j s early contact
  rcases index_values j with rfl | rfl | rfl | rfl
  · exact early.ne (contact_time_eq fitsLeft.line contact)
  · exact clearsBefore_sound fitsRight.line fitsRight.limits hr time right early contact
  · exact capsClear 2 (.inl rfl) s contact
  · exact capsClear 3 (.inr rfl) s contact

private theorem fromEitherCap_contains {ms : Fin 4 → Mirror} {r : Ray} {b : BoxRay}
    {j : Fin 4} {t c : ℝ} (line : base (ms j) c) (hr : b.Contains r)
    (cBounds : c∈Set.Icc (1:ℝ) (1+(capSeparation:ℝ)))
    (speed : 0<b.direction.2.lower)
    (hit : ClosedContact r (ms j) t) : (fromEitherCap b).Contains (afterHit r (ms j) t) := by
  have cBox : capHeights.Contains c := by
    dsimp [capHeights,Ball.Contains]
    push_cast
    exact abs_le.mpr ⟨by linarith only [cBounds.1],by linarith only [cBounds.2]⟩
  have gap : 0<b.direction.2.gap := by
    dsimp [Ball.lower,Ball.gap] at *
    exact speed.trans_le (sub_le_sub_right (le_abs_self _) _)
  have up : 0<r.direction.2 := by
    have positive : (0:ℝ)<(b.direction.2.lower:ℝ) := by exact_mod_cast speed
    exact positive.trans_le (Ball.lower_le hr.2.2)
  have level := level_at_closed_point line hit.2.1
  have time : t=(c-r.origin.2)/r.direction.2 :=
    (eq_div_iff up.ne').mpr (by
      change r.origin.2+t*r.direction.2=c at level
      linarith only [level])
  have timeBox := Ball.ratio_contains (Ball.sub_contains cBox hr.1.2) hr.2.2 gap
  rw [←time] at timeBox
  have location := BoxRay.advance_contains hr timeBox
  have turn : reflected (ms j) r.direction=(r.direction.1,-r.direction.2) := by
    rw [←Prod.eta (p := r.direction),reflected_base line]
  refine ⟨⟨Ball.round_contains location.1,?_⟩,?_⟩
  · exact level.symm ▸ cBox
  · change BoxPoint.Contains (b.direction.1.round,b.direction.2.neg.round) (reflected (ms j) r.direction)
    rw [turn]
    exact ⟨Ball.round_contains hr.2.1,Ball.round_contains (Ball.neg_contains hr.2.2)⟩

private theorem lower_segment_transfer {m : Mirror} {x y : ℝ} {band : ℚ × ℚ}
    (line : base m 1) (away : EndpointsAway m band)
    (insideX : x∈Set.Icc (band.1:ℝ) (band.2:ℝ))
    (insideY : y∈Set.Icc (band.1:ℝ) (band.2:ℝ))
    (member : (y,1)∈m.closedSegment) : (x,1)∈m.reflectingSegment := by
  have bounds := (ObtuseCornerReduction.horizontal_closed line y).mp member
  have lo : ∃ x, (x=m.startPoint.1 ∨ x=m.endPoint.1) ∧ x≤y := by
    rcases le_total m.startPoint.1 m.endPoint.1 with order | order
    · exact ⟨m.startPoint.1,.inl rfl,by simpa only [min_eq_left order] using bounds.1⟩
    · exact ⟨m.endPoint.1,.inr rfl,by simpa only [min_eq_right order] using bounds.1⟩
  have hi : ∃ x, (x=m.startPoint.1 ∨ x=m.endPoint.1) ∧ y≤x := by
    rcases le_total m.startPoint.1 m.endPoint.1 with order | order
    · exact ⟨m.endPoint.1,.inr rfl,by simpa only [max_eq_right order] using bounds.2⟩
    · exact ⟨m.startPoint.1,.inl rfl,by simpa only [max_eq_left order] using bounds.2⟩
  obtain ⟨a,isA,aLower⟩ := lo
  obtain ⟨z,isZ,zHigher⟩ := hi
  have aBefore := (away a isA).resolve_right (not_lt_of_ge (aLower.trans insideY.2))
  have zAfter := (away z isZ).resolve_left (not_lt_of_ge (insideY.1.trans zHigher))
  apply ObtuseNearApexEscape.horizontal_interior_of_strict_bounds line
  · have aMin : min m.startPoint.1 m.endPoint.1≤a := isA.elim
      (fun eq => eq.symm ▸ min_le_left _ _) (fun eq => eq.symm ▸ min_le_right _ _)
    exact aMin.trans_lt (aBefore.trans_le insideX.1)
  · have zMax : z≤max m.startPoint.1 m.endPoint.1 := isZ.elim
      (fun eq => eq.symm ▸ le_max_left _ _) (fun eq => eq.symm ▸ le_max_right _ _)
    exact (insideX.2.trans_lt zAfter).trans_le zMax

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem either_cap_certificate : alternatingChecks 12 launchBox=true := by decide +kernel

private structure WedgeAscent (r : Ray) : Prop where
  startsLeft : r.origin.1=(-9)*r.origin.2
  positiveHeight : 0<r.origin.2
  belowNear : r.origin.2<1
  up : 0<r.direction.2
  rateLower : (-3)*r.direction.2<r.direction.1
  rateUpper : r.direction.1<3*r.direction.2

private theorem checked_ascent {b : BoxRay} {r : Ray} (hr : b.Contains r)
    (left : r.origin.1=(-9)*r.origin.2) (checked : riseCheck b=true) :
    WedgeAscent r ∧ 0<b.direction.2.lower := by
  obtain ⟨shape,below⟩ := (Bool.and_eq_true _ _).mp checked
  obtain ⟨_,height,speed,lower,upper⟩ := of_decide_eq_true shape
  have y0 : 0<r.origin.2 := by
    have h : (0:ℝ)<(b.origin.2.lower:ℝ) := by exact_mod_cast height
    exact h.trans_le (Ball.lower_le hr.1.2)
  have y1 : r.origin.2<1 := by
    have h : (b.origin.2.upper:ℝ)<1 := by exact_mod_cast (of_decide_eq_true below : b.origin.2.upper<1)
    exact (Ball.le_upper hr.1.2).trans_lt h
  have dy : 0<r.direction.2 := by
    have h : (0:ℝ)<(b.direction.2.lower:ℝ) := by exact_mod_cast speed
    exact h.trans_le (Ball.lower_le hr.2.2)
  have slowLeft : (-3)*r.direction.2<r.direction.1 := sub_pos.mp (by
    have h : (0:ℝ)<((supportRate (.tilt (-3)) b.direction).lower:ℝ) := by exact_mod_cast lower
    simpa [Face.rateReal,sideValue] using h.trans_le (Ball.lower_le (rate_contains (.tilt (-3)) hr.2)))
  have slowRight : r.direction.1<3*r.direction.2 := sub_neg.mp (by
    have h : ((supportRate (.tilt 3) b.direction).upper:ℝ)<0 := by exact_mod_cast upper
    exact (Ball.le_upper (rate_contains (.tilt 3) hr.2)).trans_lt h)
  exact ⟨⟨left,y0,y1,dy,slowLeft,slowRight⟩,speed⟩

private theorem ascent_only_caps {ms : Fin 4 → Mirror} {K : ℝ} {r : Ray}
    (geo : Layout ms (-9) 8 1 K) (ascent : WedgeAscent r)
    {j : Fin 4} {t : ℝ} (hit : ClosedContact r (ms j) t) : j=2 ∨ j=3 := by
  rcases index_values j with rfl | rfl | rfl | rfl
  · have line := side_at_closed_point geo.left hit.2.1
    have strict : 0<t*(r.direction.1+9*r.direction.2) :=
      mul_pos hit.1 (by linarith only [ascent.rateLower,ascent.up])
    dsimp only [sideValue,advance] at line
    nlinarith only [line,ascent.startsLeft,strict]
  · have line := side_at_closed_point geo.right hit.2.1
    have strict : t*(r.direction.1-8*r.direction.2)<0 :=
      mul_neg_of_pos_of_neg hit.1 (by linarith only [ascent.rateUpper,ascent.up])
    dsimp only [sideValue,advance] at line
    nlinarith only [line,ascent.startsLeft,strict,ascent.positiveHeight]
  · exact .inl rfl
  · exact .inr rfl

private theorem before_upper_gap_returns_below {ms : Fin 4 → Mirror} {K : ℝ} {r : Ray} {b : BoxRay}
    (geo : Layout ms (-9) 8 1 K) (small : K≤1+(capSeparation:ℝ))
    (hr : b.Contains r) (ascent : WedgeAscent r) (speed : 0<b.direction.2.lower)
    (away : EndpointsAway (ms 2) ((nearLanding b).lower-6*capSeparation,(nearLanding b).upper+6*capSeparation))
    {t : ℝ} (first : ClosedContact r (ms 3) t) (noEarlier : ∀ s, s<t → ¬Hit r (ms 2) s) :
    CapsClear ms (afterHit r (ms 3) t) := by
  let τ := contactTime (.flat 1) r
  let x := (advance r.origin r.direction τ).1
  have zHeight : (advance r.origin r.direction τ).2=1 := by
    have on := ray_on_support (f := .flat 1) (r := r) ascent.up.ne'
    simpa [Face.signedReal,τ,sub_eq_zero] using on
  have above := level_at_closed_point geo.far first.2.1
  have dt : (t-τ)*r.direction.2=K-1 := by
    change r.origin.2+t*r.direction.2=K at above
    change r.origin.2+τ*r.direction.2=1 at zHeight
    linarith only [above,zHeight,show (t-τ)*r.direction.2=t*r.direction.2-τ*r.direction.2 by ring]
  have tLater : τ<t := sub_pos.mp (pos_of_mul_pos_left
    (by rw [dt]; exact sub_pos.mpr geo.heights) ascent.up.le)
  have tPos : 0<τ := div_pos (by simpa [Face.signedReal] using sub_pos.mpr ascent.belowNear) ascent.up
  have gap : 0<(supportRate (.flat 1) b.direction).gap := by
    change 0<b.direction.2.gap
    dsimp [Ball.lower,Ball.gap] at *
    exact speed.trans_le (sub_le_sub_right (le_abs_self _) _)
  have xBox : (nearLanding b).Contains x :=
    (BoxRay.advance_contains hr (time_contains (.flat 1) hr gap)).1
  have xIn : x∈Set.Icc (((nearLanding b).lower-6*capSeparation:ℚ):ℝ)
      (((nearLanding b).upper+6*capSeparation:ℚ):ℝ) := by
    have d0 : (0:ℝ)≤(capSeparation:ℝ) := by norm_num [capSeparation]
    constructor <;> push_cast
    · linarith only [Ball.lower_le xBox,d0]
    · linarith only [Ball.le_upper xBox,d0]
  let a := afterHit r (ms 3) t
  have direction : a.direction=(r.direction.1,-r.direction.2) := by
    change reflected (ms 3) r.direction=_
    rw [←Prod.eta (p := r.direction),reflected_base geo.far]
  have height : a.origin.2=K := above
  intro j cap s contact
  rcases cap with rfl | rfl
  · let y := (advance a.origin a.direction s).1
    have fall : (advance a.origin a.direction s).2=1 := level_at_closed_point geo.near contact.2.1
    have sV : s*r.direction.2=K-1 := by
      change a.origin.2+s*a.direction.2=1 at fall
      rw [height,direction] at fall
      dsimp only [Prod.snd] at fall
      linarith only [fall]
    have sEq : s=t-τ := mul_right_cancel₀ ascent.up.ne' (sV.trans dt.symm)
    have landing : y=x+2*s*r.direction.1 := by
      dsimp only [y,x,advance]
      rw [direction]
      change r.origin.1+t*r.direction.1+s*r.direction.1=
        r.origin.1+τ*r.direction.1+2*s*r.direction.1
      rw [sEq]
      ring
    have lowShift := mul_le_mul_of_nonneg_left ascent.rateLower.le contact.1.le
    have highShift := mul_le_mul_of_nonneg_left ascent.rateUpper.le contact.1.le
    have yIn : y∈Set.Icc (((nearLanding b).lower-6*capSeparation:ℚ):ℝ)
        (((nearLanding b).upper+6*capSeparation:ℚ):ℝ) := by
      constructor <;> push_cast
      · nlinarith only [Ball.lower_le xBox,landing,lowShift,sV,small]
      · nlinarith only [Ball.le_upper xBox,landing,highShift,sV,small]
    have downHits : (y,1)∈(ms 2).closedSegment := by
      have point : advance a.origin a.direction s=(y,1) := Prod.ext rfl fall
      exact point ▸ contact.2.1
    have upInterior := lower_segment_transfer geo.near away xIn yIn downHits
    have upPoint : advance r.origin r.direction τ=(x,1) := Prod.ext rfl zHeight
    have line : (Face.flat 1).fits (ms 2) := by simpa [Face.fits] using geo.near
    have nz := (transverse_iff line).mpr (show (Face.flat 1).rateReal r.direction≠0 from ascent.up.ne')
    exact noEarlier τ tLater ⟨tPos,upPoint.symm ▸ upInterior,sub_ne_zero.mp nz⟩
  · have far := level_at_closed_point geo.far contact.2.1
    have down := mul_neg_of_pos_of_neg contact.1 (neg_neg_of_pos ascent.up)
    change a.origin.2+s*a.direction.2=K at far
    rw [height,direction] at far
    dsimp only [Prod.snd] at far
    linarith only [far,down]

private theorem ascent_with_either_cap {ms : Fin 4 → Mirror} {K : ℝ} {r : Ray} {b : BoxRay}
    (geo : Layout ms (-9) 8 1 K) (small : K≤1+(capSeparation:ℝ))
    (hr : b.Contains r) (ascent : WedgeAscent r) (speed : 0<b.direction.2.lower)
    (away : EndpointsAway (ms 2) ((nearLanding b).lower-6*capSeparation,(nearLanding b).upper+6*capSeparation))
    (next : ∀ a, (fromEitherCap b).Contains a → CapsClear ms a →
      EscapesWithReflectingTips ms a ∧ Escapes ms a) :
    EscapesWithReflectingTips ms r ∧ Escapes ms r := by
  have move : r.direction≠(0,0) := fun zero => ascent.up.ne' (congrArg Prod.snd zero)
  have continuation (j : Fin 4) (t : ℝ) (hit : ClosedContact r (ms j) t)
      (early : ∀ s, s<t → ¬Hit r (ms 2) s) :
      EscapesWithReflectingTips ms (afterHit r (ms j) t) ∧ Escapes ms (afterHit r (ms j) t) := by
    rcases ascent_only_caps geo ascent hit with rfl | rfl
    · have height : (afterHit r (ms 2) t).origin.2=1 := level_at_closed_point geo.near hit.2.1
      have dir : (afterHit r (ms 2) t).direction=(r.direction.1,-r.direction.2) := by
        change reflected (ms 2) r.direction=_
        rw [←Prod.eta (p := r.direction),reflected_base geo.near]
      have falls : (afterHit r (ms 2) t).direction.2<0 := by
        rw [dir]
        exact neg_neg_of_pos ascent.up
      have room : (1:ℝ)≤1+(capSeparation:ℝ) := by norm_num [capSeparation]
      exact next _ (fromEitherCap_contains geo.near hr ⟨le_rfl,room⟩ speed hit)
        (low_descent_clears_caps geo height.le falls)
    · exact next _ (fromEitherCap_contains geo.far hr ⟨geo.heights.le,small⟩ speed hit)
        (before_upper_gap_returns_below geo small hr ascent speed away hit early)
  constructor
  · apply ReflectingBranchCertificate.escape_if_every_first_continuation_escapes move
    intro j t first
    exact (continuation j t first.1 (fun s early lower => first.2 2 s early
      (closed_contact_of_hit lower))).1
  · rcases next_contact ms r with ⟨j,t,first⟩ | clear
    · exact .bounce r j t first.1 first.2
        (continuation j t (closed_contact_of_hit first.1) (first.2 2)).2
    · exact .free r move clear

private theorem prepend_first_escape {n : ℕ} {ms : Fin n → Mirror} {r : Ray} {i : Fin n} {t : ℝ}
    (hit : Hit r (ms i) t) (first : ClosedFirst ms r i t)
    (continues : EscapesWithReflectingTips ms (afterHit r (ms i) t) ∧ Escapes ms (afterHit r (ms i) t)) :
    EscapesWithReflectingTips ms r ∧ Escapes ms r :=
  ⟨ObtuseCapTipHandoff.prepend_closed_prefix (.hit first (.nil _)) continues.1,
    .bounce r i t hit (fun j s early h => first.2 j s early (closed_contact_of_hit h)) continues.2⟩

private theorem alternating_either_cap_sound {ms : Fin 4 → Mirror} {K : ℝ}
    (geo : Layout ms (-9) 8 1 K) (small : K≤1+(capSeparation:ℝ))
    (fitsLeft : (boxRanges 0).Fits (ms 0)) (fitsRight : (boxRanges 1).Fits (ms 1))
    (n : ℕ) {r : Ray} {b : BoxRay} (hr : b.Contains r) (clears : CapsClear ms r)
    (checked : alternatingChecks n b=true)
    (away : ∀ band∈crossingBands n b, EndpointsAway (ms 2) band) :
    EscapesWithReflectingTips ms r ∧ Escapes ms r := by
  induction n generalizing r b with
  | zero =>
    obtain ⟨left,east⟩ := (Bool.and_eq_true _ _).mp checked
    obtain ⟨first,hit,next⟩ := checked_left_hit fitsLeft fitsRight hr clears left
    refine prepend_first_escape hit first (eastward_sound geo next ?_ east)
    intro j now
    have eq : j=0 := Option.some.inj now
    subst j
    exact on_face fitsLeft.line first.1.2.1
  | succ n ih =>
    simp only [alternatingChecks,Bool.and_eq_true] at checked
    obtain ⟨⟨left,up⟩,rest⟩ := checked
    obtain ⟨first,hit,afterLeft⟩ := checked_left_hit fitsLeft fitsRight hr clears left
    have startLeft : (afterHit r (ms 0) (contactTime (.tilt (-9)) r)).origin.1=
        (-9)*(afterHit r (ms 0) (contactTime (.tilt (-9)) r)).origin.2 := by
      have on := side_at_closed_point geo.left first.1.2.1
      exact sub_eq_zero.mp on
    obtain ⟨ascent,speed⟩ := checked_ascent afterLeft startLeft up
    refine prepend_first_escape hit first
      (ascent_with_either_cap geo small afterLeft ascent speed (away _ List.mem_cons_self) ?_)
    intro a inBox capClear
    exact ih inBox capClear rest (fun band member => away band (List.mem_cons_of_mem _ member))

/-- If the caps are separated by at most one millionth of the lower
height, any of the twelve cap reflections can use either horizontal
mirror. The guard keeps the two lower crossings around an upper
reflection on the same side of each lower mirror endpoint. -/
theorem escape_with_either_horizontal_mirror {ms : Fin 4 → Mirror} {K : ℝ}
    (geo : Layout ms (-9) 8 1 K) (small : K≤1+1/1000000)
    (fitsLeft : (boxRanges 0).Fits (ms 0)) (fitsRight : (boxRanges 1).Fits (ms 1))
    (away : ∀ band∈lowerCrossingBands, ∀ x, x=(ms 2).startPoint.1 ∨ x=(ms 2).endPoint.1 →
      x<(band.1:ℝ) ∨ (band.2:ℝ)<x)
    (p : Point) (v : ℝ) (x : |p.1-(686/125:ℝ)|≤1/5000) (y : |p.2-(49/50:ℝ)|≤1/5000)
    (angle : |v+1|≤1/5000) :
    EscapesWithReflectingTips ms ⟨p,(-69/10,v)⟩ ∧ Escapes ms ⟨p,(-69/10,v)⟩ := by
  have enclosed : launchBox.Contains ⟨p,(-69/10,v)⟩ := by
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · simpa [launchBox,Ball.Contains] using x
    · simpa [launchBox,Ball.Contains] using y
    · simp [launchBox,Ball.Contains,Ball.const]
    · simpa [launchBox,Ball.Contains,sub_neg_eq_add] using angle
  have low : p.2≤1 := by linarith only [(abs_le.mp y).2]
  have down : v<0 := by linarith only [(abs_le.mp angle).2]
  have bound : K≤1+(capSeparation:ℝ) := by simpa [capSeparation] using small
  exact alternating_either_cap_sound geo bound fitsLeft fitsRight 12 enclosed
    (low_descent_clears_caps geo low down) either_cap_certificate away

def roundedCrossingBands : List (ℚ × ℚ) :=
  [(-314/100,-311/100),(-522/100,-520/100),(-611/100,-609/100),
   (-656/100,-654/100),(-680/100,-678/100),(-690/100,-687/100),
   (-690/100,-687/100),(-679/100,-676/100),(-653/100,-650/100),
   (-605/100,-601/100),(-509/100,-505/100),(-278/100,-271/100)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rounded_bands_cover :
    lowerCrossingBands.all (fun band => roundedCrossingBands.any
      (fun span => decide (span.1≤band.1 ∧ band.2≤span.2)))=true := by decide +kernel

/-- The near endpoints only need to avoid the twelve listed rational
intervals to allow either mirror at each horizontal reflection. -/
theorem escape_with_either_cap_of_rounded_bands {ms : Fin 4 → Mirror} {K : ℝ}
    (geo : Layout ms (-9) 8 1 K) (small : K≤1+1/1000000)
    (fitsLeft : (boxRanges 0).Fits (ms 0)) (fitsRight : (boxRanges 1).Fits (ms 1))
    (away : ∀ band∈roundedCrossingBands, ∀ x, x=(ms 2).startPoint.1 ∨ x=(ms 2).endPoint.1 →
      x<(band.1:ℝ) ∨ (band.2:ℝ)<x)
    (p : Point) (v : ℝ) (x : |p.1-(686/125:ℝ)|≤1/5000) (y : |p.2-(49/50:ℝ)|≤1/5000)
    (angle : |v+1|≤1/5000) :
    EscapesWithReflectingTips ms ⟨p,(-69/10,v)⟩ ∧ Escapes ms ⟨p,(-69/10,v)⟩ := by
  apply escape_with_either_horizontal_mirror geo small fitsLeft fitsRight _ p v x y angle
  intro band present z endpoint
  obtain ⟨span,member,cert⟩ := List.any_eq_true.mp (List.all_eq_true.mp rounded_bands_cover band present)
  obtain ⟨lo,hi⟩ := of_decide_eq_true cert
  have lower : (span.1:ℝ)≤(band.1:ℝ) := by exact_mod_cast lo
  have upper : (band.2:ℝ)≤(span.2:ℝ) := by exact_mod_cast hi
  exact (away span member z endpoint).elim
    (fun before => .inl (before.trans_le lower)) (fun after => .inr (upper.trans_lt after))

#print axioms before_upper_gap_returns_below
#print axioms alternating_either_cap_sound
#print axioms escape_with_either_horizontal_mirror
#print axioms escape_with_either_cap_of_rounded_bands

open ReflectingBranchCertificate (QRay point)
open ReflectingItineraryCertificate (checkInteriorItinerary extend_of_checkInteriorItinerary itineraryEnd no_contact_of_check)
open RationalContactTrace (escapeWord escape_word_checks)
open ObtuseReflectingEndpointNeighborhood (CountedTipPrefix)
open ObtuseDeepTraceExample (source launch)

private def exampleRange (i : Fin 4) : ContactRange :=
  match i.val with
  | 0 => ⟨.tilt (-9),⟨none,none⟩,some (-1/50,4/5)⟩
  | 1 => ⟨.tilt 8,⟨some (1/40),none⟩,none⟩
  | 2 => ⟨.flat 1,⟨some (-63/10),some (-21/5)⟩,some (-63/10,-21/5)⟩
  | _ => ⟨.flat (1+1/1000000),⟨some (-8),some (-2)⟩,some (-8,-2)⟩

noncomputable def mixedMirrors (i : Fin 4) : Mirror :=
  match i.val with
  | 0 => ⟨(9,-1),(-72,8),by norm_num⟩
  | 1 => ⟨(1/5,1/40),(64,8),by norm_num⟩
  | 2 => ⟨(-63/10,1),(-21/5,1),by norm_num⟩
  | _ => ⟨(-8,1+1/1000000),(-2,1+1/1000000),by norm_num⟩

def mixedWord : List (Fin 4) :=
  [0,3,0,2,0,2,0,3,0,3,0,3,0,3,0,3,0,3,0,2,0,2,0,3,0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem mixed_found : escapeWord exampleRange 25 launch=some mixedWord := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem mixed_interior : checkInteriorItinerary exampleRange mixedWord launch=true := by decide +kernel

private theorem mixedFits (i : Fin 4) : (exampleRange i).Fits (mixedMirrors i) := by
  rcases index_values i with rfl | rfl | rfl | rfl
  · refine ⟨by norm_num [exampleRange,Face.fits,side,mixedMirrors],?_,?_⟩
    · simp [exampleRange,Bounds.containsReal]
    · intro lo hi tag z line after before
      norm_num [exampleRange] at tag
      obtain ⟨rfl,rfl⟩ := tag
      have x : z.1=(-9)*z.2 := sub_eq_zero.mp (by
        simpa [exampleRange,Face.signedReal,sideValue] using line)
      rw [show z=((-9)*z.2,z.2) from Prod.ext x rfl]
      apply ObtuseDirectTipEscape.tilted_closed (q := -9) (by norm_num [mixedMirrors,side])
      · have lo : (-1/50:ℝ)≤z.2 := by simpa [exampleRange,Face.coordReal,neg_div,one_div] using after
        norm_num [mixedMirrors]
        linarith only [lo]
      · have hi : z.2≤(4/5:ℝ) := by simpa [exampleRange,Face.coordReal] using before
        norm_num [mixedMirrors]
        linarith only [hi]
  · refine ⟨by norm_num [exampleRange,Face.fits,side,mixedMirrors],?_,?_⟩
    · intro z hit
      have lower := (ObtuseApexEscapeFan.height_range hit).1
      norm_num [exampleRange,Bounds.containsReal,Face.coordReal,mixedMirrors] at lower ⊢
      exact ⟨lower,fun _ impossible => by simp at impossible⟩
    · intro lo hi tag
      simp [exampleRange] at tag
  · have line : base (mixedMirrors 2) 1 := by norm_num [mixedMirrors,base]
    refine ⟨by simpa [exampleRange,Face.fits] using line,?_,?_⟩
    · intro z hit
      have height := level_at_closed_point line hit
      have inside := (ObtuseCornerReduction.horizontal_closed line z.1).mp
        ((show z=(z.1,1) from Prod.ext rfl height) ▸ hit)
      norm_num [mixedMirrors,exampleRange,Face.coordReal,Bounds.containsReal,neg_div] at inside ⊢
      exact inside
    · intro lo hi tag z level after before
      norm_num [exampleRange] at tag
      obtain ⟨rfl,rfl⟩ := tag
      have height : z.2=1 := by simpa [exampleRange,Face.signedReal,sub_eq_zero] using level
      rw [show z=(z.1,1) from Prod.ext rfl height]
      apply (ObtuseCornerReduction.horizontal_closed line z.1).mpr
      norm_num [mixedMirrors,exampleRange,Face.coordReal,neg_div] at after before ⊢
      exact ⟨after,before⟩
  · have line : base (mixedMirrors 3) (1+1/1000000) := by norm_num [mixedMirrors,base]
    refine ⟨by norm_num [exampleRange,Face.fits,mixedMirrors,base],?_,?_⟩
    · intro z hit
      have height := level_at_closed_point line hit
      have inside := (ObtuseCornerReduction.horizontal_closed line z.1).mp
        ((show z=(z.1,1+1/1000000) from Prod.ext rfl height) ▸ hit)
      norm_num [mixedMirrors,exampleRange,Face.coordReal,Bounds.containsReal] at inside ⊢
      exact inside
    · intro lo hi tag z level after before
      norm_num [exampleRange] at tag
      obtain ⟨rfl,rfl⟩ := tag
      have height : z.2=1+1/1000000 := by
        norm_num [exampleRange,Face.signedReal,sub_eq_zero] at level ⊢
        linarith only [level]
      rw [show z=(z.1,1+1/1000000) from Prod.ext rfl height]
      apply (ObtuseCornerReduction.horizontal_closed line z.1).mpr
      norm_num [mixedMirrors,exampleRange,Face.coordReal] at after before ⊢
      exact ⟨after,before⟩

private theorem counted_clear {n : ℕ} {ms : Fin n → Mirror}
    {start a : Ray} {w : List (Fin n)} {count : ℕ}
    (path : CountedTipPrefix ms start w a count) (zero : count=0) :
    ClearPrefix ms start w a := by
  induction path with
  | nil => exact .nil
  | interior _ first hit ih =>
    refine .next (ih zero) ⟨hit,fun j s early inner => first.2 j s early (closed_contact_of_hit inner)⟩ ?_
    intro j s positive early across member
    exact first.2 j s early ⟨positive,member,sub_ne_zero.mpr across⟩
  | tip _ _ _ _ => omega

theorem mixed_mirrors_disjoint : ∀ i j, i≠j →
    Disjoint (mixedMirrors i).closedSegment (mixedMirrors j).closedSegment := by
  suffices ordered : ∀ i j : Fin 4, i.val<j.val →
      Disjoint (mixedMirrors i).closedSegment (mixedMirrors j).closedSegment by
    intro i j different
    rcases lt_or_gt_of_ne (fun eq => different (Fin.ext eq)) with less | greater
    · exact ordered i j less
    · exact (ordered j i greater).symm
  intro i j order
  apply Set.disjoint_left.mpr
  intro z a b
  have left {p : Point} (hit : p∈(mixedMirrors 0).closedSegment) : p.1=(-9)*p.2 := by
    have h := on_face (mixedFits 0).line hit
    norm_num [exampleRange,Face.signedReal,sideValue] at h
    linarith only [h]
  have right {p : Point} (hit : p∈(mixedMirrors 1).closedSegment) : p.1=8*p.2 ∧ 0<p.2 := by
    have h := on_face (mixedFits 1).line hit
    have lo := ((mixedFits 1).limits p hit).1 (1/40) rfl
    have positive : (1/40:ℝ)≤p.2 := by simpa [exampleRange,Face.coordReal] using lo
    exact ⟨by simpa [exampleRange,Face.signedReal,sideValue,sub_eq_zero] using h,by linarith only [positive]⟩
  have near {p : Point} (hit : p∈(mixedMirrors 2).closedSegment) :
      p.2=1 ∧ (-63/10:ℝ)≤p.1 ∧ p.1≤ -21/5 := by
    have h := on_face (mixedFits 2).line hit
    have lo := ((mixedFits 2).limits p hit).1 (-63/10) rfl
    have hi := ((mixedFits 2).limits p hit).2 (-21/5) rfl
    exact ⟨by simpa [exampleRange,Face.signedReal,sub_eq_zero] using h,
      by simpa [exampleRange,Face.coordReal,neg_div] using lo,
      by simpa [exampleRange,Face.coordReal,neg_div] using hi⟩
  have far {p : Point} (hit : p∈(mixedMirrors 3).closedSegment) :
      p.2=1+1/1000000 ∧ (-8:ℝ)≤p.1 ∧ p.1≤ -2 := by
    have line : base (mixedMirrors 3) (1+1/1000000) := by norm_num [mixedMirrors,base]
    have lo := ((mixedFits 3).limits p hit).1 (-8) rfl
    have hi := ((mixedFits 3).limits p hit).2 (-2) rfl
    exact ⟨level_at_closed_point line hit,by simpa [exampleRange,Face.coordReal] using lo,
      by simpa [exampleRange,Face.coordReal] using hi⟩
  rcases index_values i with rfl | rfl | rfl | rfl <;>
    rcases index_values j with rfl | rfl | rfl | rfl <;> norm_num at order
  · linarith only [left a,(right b).1,(right b).2]
  · linarith only [left a,(near b).1,(near b).2.1]
  · linarith only [left a,(far b).1,(far b).2.1]
  · linarith only [(right a).1,(near b).1,(near b).2.2]
  · linarith only [(right a).1,(far b).1,(far b).2.2]
  · linarith only [(near a).1,(far b).1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Two horizontal mirrors one millionth of a unit apart give a clear
25-reflection escape that uses both mirrors. -/
theorem mixed_cap_example :
    ∃ a, ClearPrefix mixedMirrors ⟨source,(-69/10,-1)⟩ mixedWord a ∧
      (∀ j t, ¬ClosedContact a (mixedMirrors j) t) ∧
      EscapesWithReflectingTips mixedMirrors ⟨source,(-69/10,-1)⟩ ∧
      Escapes mixedMirrors ⟨source,(-69/10,-1)⟩ := by
  have bounds (j : Fin 4) {lo hi : ℚ} (tag : (exampleRange j).required=some (lo,hi)) :
      min ((exampleRange j).face.coordReal (mixedMirrors j).startPoint)
          ((exampleRange j).face.coordReal (mixedMirrors j).endPoint)≤(lo:ℝ) ∧
        (hi:ℝ)≤max ((exampleRange j).face.coordReal (mixedMirrors j).startPoint)
          ((exampleRange j).face.coordReal (mixedMirrors j).endPoint) := by
    rcases index_values j with rfl | rfl | rfl | rfl <;> norm_num [exampleRange] at tag
    all_goals obtain ⟨rfl,rfl⟩ := tag
    all_goals norm_num [exampleRange,mixedMirrors,Face.coordReal]
  let finish := itineraryEnd exampleRange mixedWord launch
  have path := extend_of_checkInteriorItinerary mixedFits bounds mixedWord launch
    mixed_interior (CountedTipPrefix.nil (ms := mixedMirrors) (start := launch.real))
  have path0 : CountedTipPrefix mixedMirrors launch.real mixedWord finish.real 0 := by
    simpa only [List.nil_append] using path
  have clear := no_contact_of_check mixedFits finish (escape_word_checks mixed_found).2.2
  have moving : finish.real.direction≠(0,0) := by
    have nz : finish.direction.2≠0 := by decide +kernel
    intro stopped
    have dy : (finish.direction.2:ℝ)=0 := congrArg Prod.snd stopped
    exact nz (by exact_mod_cast dy)
  have start : launch.real=⟨source,(-69/10,-1)⟩ := by
    norm_num [launch,QRay.real,point,source]
  have route := counted_clear path0 rfl
  rw [start] at route
  exact ⟨finish.real,route,clear,both_escape_of_clear_prefix route moving clear⟩

#print axioms mixed_cap_example
#print axioms mixed_mirrors_disjoint

def trialSlope (i : Fin 3) : ℚ := -1+((i.val:ℚ)-1)/5000

private def trialBox (i : Fin 3) : BoxRay :=
  ⟨(⟨686/125,1/200000⟩,⟨49/50,1/200000⟩),
    (Ball.const (-69/10),⟨trialSlope i,1/1000000⟩)⟩

private def trialBands (i : Fin 3) : List (ℚ × ℚ) := crossingBands 12 (trialBox i)

private def bandsSeparate (xs ys : List (ℚ × ℚ)) : Bool :=
  xs.all (fun x => ys.all (fun y => decide (x.2<y.1 ∨ y.2<x.1)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem trials_check : (List.finRange 3).all (fun i => alternatingChecks 12 (trialBox i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem all_pairs_separate :
    bandsSeparate (trialBands 0) (trialBands 1)=true ∧
      bandsSeparate (trialBands 0) (trialBands 2)=true ∧
      bandsSeparate (trialBands 1) (trialBands 2)=true := by
  decide +kernel

private def inTrialBand (i : Fin 3) (x : ℝ) : Prop :=
  ∃ b∈trialBands i, (b.1:ℝ)≤x ∧ x≤(b.2:ℝ)

private theorem trialBands_separate {i j : Fin 3}
    (checked : bandsSeparate (trialBands i) (trialBands j)=true) (x : ℝ) :
    ¬(inTrialBand i x ∧ inTrialBand j x) := by
  rintro ⟨⟨a,aIn,alo,ahi⟩,⟨b,bIn,blo,bhi⟩⟩
  have apart := List.all_eq_true.mp (List.all_eq_true.mp checked a aIn) b bIn
  rcases (of_decide_eq_true apart : a.2<b.1 ∨ b.2<a.1) with ab | ba
  · have real : (a.2:ℝ)<(b.1:ℝ) := by exact_mod_cast ab
    exact blo.not_gt (ahi.trans_lt real)
  · have real : (b.2:ℝ)<(a.1:ℝ) := by exact_mod_cast ba
    exact alo.not_gt (bhi.trans_lt real)

private theorem three_candidates_not_blocked_by_two {a b c d e f : Prop}
    (first : a ∨ b) (second : c ∨ d) (third : e ∨ f)
    (ac : ¬(a ∧ c)) (bd : ¬(b ∧ d)) (ae : ¬(a ∧ e)) (bf : ¬(b ∧ f))
    (ce : ¬(c ∧ e)) (df : ¬(d ∧ f)) : False := by tauto

set_option maxHeartbeats 2000000 in
private theorem trial_avoids_two_endpoints (m : Mirror) :
    ∃ i : Fin 3, ∀ b∈trialBands i, EndpointsAway m b := by
  classical
  let L := m.startPoint.1
  let R := m.endPoint.1
  suffices ∃ i, ¬inTrialBand i L ∧ ¬inTrialBand i R by
    obtain ⟨i,noL,noR⟩ := this
    refine ⟨i,fun b present x atEnd => ?_⟩
    have outside : ¬inTrialBand i x := atEnd.elim (fun h => h.symm ▸ noL) (fun h => h.symm ▸ noR)
    by_contra! both
    exact outside ⟨b,present,both.1,both.2⟩
  by_contra missing
  have blocks (i : Fin 3) : inTrialBand i L ∨ inTrialBand i R := by
    by_contra! neither
    exact missing ⟨i,neither⟩
  have aL := trialBands_separate all_pairs_separate.1 L
  have aR := trialBands_separate all_pairs_separate.1 R
  have bL := trialBands_separate all_pairs_separate.2.1 L
  have bR := trialBands_separate all_pairs_separate.2.1 R
  have cL := trialBands_separate all_pairs_separate.2.2 L
  have cR := trialBands_separate all_pairs_separate.2.2 R
  exact three_candidates_not_blocked_by_two (blocks 0) (blocks 1) (blocks 2)
    aL aR bL bR cL cR

/-- At least one of three disjoint sets of crossing bands avoids both
lower endpoints. For that launch interval the upper-catch proof works
with arbitrary horizontal mirror lengths. -/
theorem common_escape_interval_with_any_horizontal_spans {ms : Fin 4 → Mirror} {K : ℝ}
    (geo : Layout ms (-9) 8 1 K) (small : K≤1+1/1000000)
    (fitsLeft : (boxRanges 0).Fits (ms 0)) (fitsRight : (boxRanges 1).Fits (ms 1)) :
    ∃ i : Fin 3, ∀ p v,
      |p.1-(686/125:ℝ)|≤1/200000 → |p.2-(49/50:ℝ)|≤1/200000 →
      |v-(trialSlope i:ℝ)|≤1/1000000 →
      EscapesWithReflectingTips ms ⟨p,(-69/10,v)⟩ ∧ Escapes ms ⟨p,(-69/10,v)⟩ := by
  obtain ⟨i,away⟩ := trial_avoids_two_endpoints (ms 2)
  refine ⟨i,fun p v x y angle => ?_⟩
  have enclosed : (trialBox i).Contains ⟨p,(-69/10,v)⟩ := by
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · simpa [trialBox,Ball.Contains] using x
    · simpa [trialBox,Ball.Contains] using y
    · simp [trialBox,Ball.Contains,Ball.const]
    · simpa [trialBox,Ball.Contains] using angle
  have below : p.2≤1 := by linarith only [(abs_le.mp y).2]
  have slopeUpper : (trialSlope i:ℝ)≤(-4999/5000:ℝ) := by
    have value : (i.val:ℝ)≤2 := by exact_mod_cast (show i.val≤2 by omega)
    dsimp only [trialSlope]
    push_cast
    linarith only [value]
  have down : v<0 := by linarith only [(abs_le.mp angle).2,slopeUpper]
  have bound : K≤1+(capSeparation:ℝ) := by simpa [capSeparation] using small
  exact alternating_either_cap_sound geo bound fitsLeft fitsRight 12 enclosed
    (low_descent_clears_caps geo below down)
    (List.all_eq_true.mp trials_check i (List.mem_finRange i)) away

#print axioms trial_avoids_two_endpoints
#print axioms common_escape_interval_with_any_horizontal_spans

end OMA.S_mo_286155.ObtuseDeepNumericBox
