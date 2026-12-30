import Lake
open Lake DSL
package crystal where
  moreLeancArgs := #["-O3"]
@[default_target]
lean_lib Programs where
  roots := #[`Crystal.Defs, `Crystal.Engine, `Crystal.Data, `Crystal.Bits, `Crystal.Perm, `Crystal.Points, `Crystal.Coords, `Crystal.Parity, `Crystal.Sound, `Crystal.Join, `Crystal.Bound, `Crystal.Whole]
  precompileModules := true

-- The runs and the final theorem. Not precompiled: loading a compiled run would repeat its search.
lean_lib Crystal where
  roots := #[`Crystal.Main]
  globs := #[.one `Crystal.Main, .submodules `Crystal.Runs]
