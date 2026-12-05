import ProjectedRightBoxes

namespace OMA.S_mo_286155.FixedApex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf0 : ProjectionCover rightMiddleBox 1 (1) (4915/4096) :=
  ProjectionCover.strip (pairs := 0) (nearFirst := true) (by decide +kernel)

private theorem leaf1 : ProjectionCover rightMiddleBox 1 (4915/4096) (10999/8192) :=
  ProjectionCover.strip (pairs := 0) (nearFirst := true) (by decide +kernel)

private theorem leaf2 : ProjectionCover rightMiddleBox 1 (10999/8192) (5841/4096) :=
  ProjectionCover.strip (pairs := 0) (nearFirst := true) (by decide +kernel)

private theorem leaf3 : ProjectionCover rightMiddleBox 1 (5841/4096) (1511/1024) :=
  ProjectionCover.strip (pairs := 0) (nearFirst := true) (by decide +kernel)

private theorem leaf4 : ProjectionCover rightMiddleBox 1 (1511/1024) (12839/8192) :=
  ProjectionCover.strip (pairs := 1) (nearFirst := false) (by decide +kernel)

private theorem leaf5 : ProjectionCover rightMiddleBox 1 (12839/8192) (3611/2048) :=
  ProjectionCover.strip (pairs := 1) (nearFirst := false) (by decide +kernel)

private theorem leaf6 : ProjectionCover rightMiddleBox 1 (3611/2048) (15431/8192) :=
  ProjectionCover.strip (pairs := 1) (nearFirst := false) (by decide +kernel)

private theorem leaf7 : ProjectionCover rightMiddleBox 1 (15431/8192) (8021/4096) :=
  ProjectionCover.strip (pairs := 1) (nearFirst := false) (by decide +kernel)

private theorem leaf8 : ProjectionCover rightMiddleBox 1 (8021/4096) (8537/4096) :=
  ProjectionCover.strip (pairs := 1) (nearFirst := true) (by decide +kernel)

private theorem leaf9 : ProjectionCover rightMiddleBox 1 (8537/4096) (18543/8192) :=
  ProjectionCover.strip (pairs := 1) (nearFirst := true) (by decide +kernel)

private theorem leaf10 : ProjectionCover rightMiddleBox 1 (18543/8192) (4923/2048) :=
  ProjectionCover.strip (pairs := 1) (nearFirst := true) (by decide +kernel)

private theorem leaf11 : ProjectionCover rightMiddleBox 1 (4923/2048) (5147/2048) :=
  ProjectionCover.strip (pairs := 1) (nearFirst := true) (by decide +kernel)

private theorem leaf12 : ProjectionCover rightMiddleBox 1 (5147/2048) (21285/8192) :=
  ProjectionCover.strip (pairs := 1) (nearFirst := true) (by decide +kernel)

private theorem leaf13 : ProjectionCover rightMiddleBox 1 (21285/8192) (10913/4096) :=
  ProjectionCover.strip (pairs := 1) (nearFirst := true) (by decide +kernel)

private theorem leaf14 : ProjectionCover rightMiddleBox 1 (10913/4096) (22791/8192) :=
  ProjectionCover.strip (pairs := 2) (nearFirst := false) (by decide +kernel)

private theorem leaf15 : ProjectionCover rightMiddleBox 1 (22791/8192) (11797/4096) :=
  ProjectionCover.strip (pairs := 2) (nearFirst := false) (by decide +kernel)

private theorem leaf16 : ProjectionCover rightMiddleBox 1 (11797/4096) (3029/1024) :=
  ProjectionCover.strip (pairs := 2) (nearFirst := false) (by decide +kernel)

private theorem leaf17 : ProjectionCover rightMiddleBox 1 (3029/1024) (24737/8192) :=
  ProjectionCover.strip (pairs := 2) (nearFirst := false) (by decide +kernel)

private theorem leaf18 : ProjectionCover rightMiddleBox 1 (24737/8192) (1571/512) :=
  ProjectionCover.strip (pairs := 2) (nearFirst := false) (by decide +kernel)

private theorem leaf19 : ProjectionCover rightMiddleBox 1 (1571/512) (12725/4096) :=
  ProjectionCover.strip (pairs := 2) (nearFirst := false) (by decide +kernel)

theorem projectedMiddlePart00 : ProjectionCover rightMiddleBox 1 (1) (12725/4096) :=
  (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf0 leaf1) (ProjectionCover.join leaf2 (ProjectionCover.join leaf3 leaf4))) (ProjectionCover.join (ProjectionCover.join leaf5 leaf6) (ProjectionCover.join leaf7 (ProjectionCover.join leaf8 leaf9)))) (ProjectionCover.join (ProjectionCover.join (ProjectionCover.join leaf10 leaf11) (ProjectionCover.join leaf12 (ProjectionCover.join leaf13 leaf14))) (ProjectionCover.join (ProjectionCover.join leaf15 leaf16) (ProjectionCover.join leaf17 (ProjectionCover.join leaf18 leaf19)))))

end OMA.S_mo_286155.FixedApex
