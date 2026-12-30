import Crystal.Defs
open Crystal
#eval (List.range 12).map fun f => (List.range 120).map (turn f)
#eval (List.range 12).map fun f => (List.range 120).map (rotate f)
