import Std

namespace FifthComponentMod25

-- Fixed prime powers with base 3 mod 4; input from the first-stage sieve.
private def rows : List (Nat × List Nat) :=
  [(73, []), (241, [121]), (3232393, [121,361]), (9345313, [121,529]),
   (25247617, [121,361]), (25349257, [121,961]), (42021121, [121,361]),
   (47750713, [121,529]), (57746281, [121,361]), (61628929, [121,961]),
   (69257737, [121,529]), (73471441, [121,361]), (78713161, [121,361]),
   (83954881, [121,361,961]), (86156113, [121,529]), (87099913, [121,361]),
   (88148257, [121,361]), (93389977, [121,361]), (96535009, [121,361])]

private def scale : Nat := 10^9
private def ceilDiv (n d : Nat) := (n+d-1)/d
private def bases : List Nat :=
  (List.range' 17 497 4).filter fun p =>
    [3,5,7,11,13,17,19,23,29,31,37,41,43].all (fun d => p == d || p % d != 0)

-- r=0 means no exceptional square can be used. fixed17 counts 17² in
-- the exact abundance product, while excluded only rules out exact squares.
private def mass (r : Nat) (excluded : List Nat) (fixed17 : Bool := false) : Nat := Id.run do
  let mut total := ceilDiv scale (4*2001)
  let mut bonus := 0
  for p in bases do
    if fixed17 && p == 17 then continue
    if excluded.contains p || p^2 % 5 == 4 then
      total := total + ceilDiv scale (p^4)
      if !excluded.contains p && p^2 % 25 == r then
        bonus := max bonus (ceilDiv (scale*(p^2-1)) (p^4))
    else
      total := total + ceilDiv scale (p^2)
  return total + bonus

-- Generous upper bounds in millionths avoid recomputing the sieve for every row.
private def cap (r : Nat) (omit17 : Bool) : Nat :=
  match r with
  | 4 => 2924
  | 9 => 3092
  | 14 => if omit17 then 2760 else 6185
  | 19 => 3466
  | _ => 2736

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem mass_certificate :
    ([false,true].all fun excluded =>
      [0,4,9,14,19].all fun r => decide
        (mass r (if excluded then [17] else []) ≤ 1000 * cap r excluded)) = true ∧
    mass 0 [29,41] true ≤ 943000 := by decide

-- Return the possible class of an *additional* exceptional square.
private def allowed (x a : Nat) (ys : List Nat) (r : Nat) : Bool := Id.run do
  let h := (x+1)/2
  let dh := (2^a + 1)*h
  let exc := ys.filter (fun y => y % 5 == 4)
  if dh % 5 == 0 then
    return r == 0 && exc.isEmpty && dh % 25 != 0 && (dh/5) % 5 == (13*x) % 5
  let valid := fun z => (h*((z+1)/5) + 13*x) % 5 == 0
  match exc with
  | [] => return r != 0 && valid r
  | [y] => return r == 0 && y % 25 != 24 && valid (y % 25)
  | _ => return false

private def survives (row : Nat × List Nat) (excluded : Bool) (a : Nat) : Bool :=
  let (x, ys) := row
  [0,4,9,14,19].any fun r =>
    allowed x a ys r &&
      decide (2 * 65*x*2^a*ys.prod*(1000000-cap r excluded) ≤
        128*(x+1)*(2^a+1)*(ys.map (·+1)).prod*1000000)

private def outcomes (excluded : Bool) : List (Nat × List Nat) := Id.run do
  let mut result := []
  for row in rows do
    let classes := ((List.range' 14 10 2).filter (survives row excluded)).map (· % 20)
    if !classes.isEmpty then result := result ++ [(row.1, classes)]
  return result

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem finite_sieve_certificate :
    outcomes false = [(73,[14,16,0,4,8,12]), (3232393,[16,0,4,8,12]),
                      (87099913,[16,0,4,8,12])] ∧
    outcomes true = [(73,[14,16,0,4,8,12])] := by decide

theorem forced_squares_certificate :
    ([3232393,87099913].all fun x =>
      let num := 128*(x+1)*122*362*290
      let den := 65*x*121*361*289
      decide (2*den*841 < num*842 ∧
        num*(2^16+1)*1000000 < 2*den*2^16*(1000000-943))) = true := by decide

end FifthComponentMod25
