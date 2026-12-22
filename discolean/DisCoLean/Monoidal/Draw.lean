import ProofWidgets.Component.HtmlDisplay
import ProofWidgets.Component.OfRpcMethod
import ProofWidgets.Component.Panel.Basic
import ProofWidgets.Presentation.Expr
import DisCoLean.Monoidal.Free

/-!
# Drawing terms of the free monoidal category with DisCoPy

A term of `Free S` is sent to Python as JSON, one constructor per rule of
`abc.MonoidalCategory`, and `discolean/draw.py` interprets it in
`discopy.monoidal.Diagram` by the monoidal functor that sends each box to the
box of the same name, and draws it with `Diagram.to_svg`. The SVG is shown in
the infoview as ProofWidgets HTML, three ways:

- `#draw t`, for a term `t`, and `#draw t, u`, for the equation between them;
- the panel `DrawPanel`, which draws the main goal when it is `Free.Rel t u`
  or `t = u` between closed terms;
- the presenter `drawPresenter`, offered on a closed subterm of type `Free S`
  selected in the goal.

Terms are evaluated, so they must be closed and their boxes and wires have a
`ToString`, the name DisCoPy draws. The Python is `DISCOPY_PYTHON` if set,
else the `.venv` of the repository, else `python3`.
-/

namespace DisCoLean.Monoidal

open Lean Meta Server ProofWidgets

namespace Free

  variable {S : Signature} [ToString S.Ob] [ToString S.Box]

  private def tyJson (X : Ty S) : Json := toJson (X.toList.map toString)

  /-- The term as `draw.py` reads it, e.g. `{"comp": [f, g]}`. -/
  def toJson : Free S → Json
    | .id X => Json.mkObj [("id", tyJson X)]
    | .box b => Json.mkObj [("box", Json.mkObj
        [("name", toString b), ("dom", tyJson (S.dom b)), ("cod", tyJson (S.cod b))])]
    | .comp f g => Json.mkObj [("comp", Json.arr #[f.toJson, g.toJson])]
    | .tensor f g => Json.mkObj [("tensor", Json.arr #[f.toJson, g.toJson])]

end Free

namespace Draw

  /-- The directory of the file being elaborated, as an absolute path. -/
  elab "this_dir%" : term => do
    let file ← IO.FS.realPath (← getFileName)
    return mkStrLit (file.parent.getD ".").toString

  /-- The Lake package `discolean`, two levels above this file. -/
  def package : System.FilePath := (System.FilePath.mk this_dir%).parent.get!.parent.get!

  def python : IO String := do
    if let some python ← IO.getEnv "DISCOPY_PYTHON" then return python
    let venv := package.parent.get! / ".venv" / "bin" / "python"
    return if ← venv.pathExists then venv.toString else "python3"

  /-- Run `draw.py` on terms written in JSON, an equation between them when
  there are several: the SVG, from its `<svg` tag. -/
  def svg (terms : List Json) (symbol := "=") : IO String := do
    let query := Json.mkObj [("terms", Json.arr terms.toArray), ("symbol", symbol)]
    let out ← IO.Process.output
      { cmd := ← python, args := #[(package / "draw.py").toString, query.compress] }
    if out.exitCode ≠ 0 then throw <| IO.userError s!"draw.py failed:\n{out.stderr}"
    match out.stdout.splitOn "<svg" with
    | _ :: rest@(_ :: _) => return "<svg" ++ "<svg".intercalate rest
    | _ => throw <| IO.userError "draw.py returned no SVG"

  /-- The SVG made transparent and drawn in the colour of the text, black
  strokes and glyphs in `currentColor` and white boxes unfilled, so that it
  reads in any theme, and shrunk to the width of the infoview. -/
  def transparent (svg : String) : String :=
    ((svg.replace "#000000" "currentColor").replace "fill: #ffffff" "fill: none").replace
      "<svg " "<svg style=\"fill: currentColor; max-width: 100%; height: auto\" "

  def html (svg : String) : Html :=
    .element "div" #[("dangerouslySetInnerHTML", Json.mkObj [("__html", transparent svg)])] #[]

  def error (msg : String) : Html :=
    .element "pre" #[("className", "red")] #[.text msg]

  /-- Draw terms written in JSON, or say why not. -/
  def render (terms : List Json) (symbol := "=") : IO Html := do
    try return html (← svg terms symbol)
    catch e => return error (toString e)

  unsafe def evalJsonUnsafe (e : Expr) : MetaM Json := evalExpr Json (mkConst ``Json) e

  @[implemented_by evalJsonUnsafe]
  opaque evalJson : Expr → MetaM Json

  /-- The JSON of a closed term `t : Free S`, if it is one. -/
  def term? (t : Expr) : MetaM (Option Json) := do
    let t ← instantiateMVars t
    if t.hasFVar || t.hasMVar then return none
    let .const ``Free _ := (← whnfR (← inferType t)).getAppFn | return none
    return some (← evalJson (← mkAppM ``Free.toJson #[t]))

  /-- The sides of `Free.Rel t u` or of `t = u`, and the symbol between them. -/
  def sides? (e : Expr) : MetaM (Option (Expr × Expr × String)) := do
    let e ← whnfR (← instantiateMVars e)
    if let some (_, t, u) := e.eq? then return some (t, u, "=")
    if e.isAppOfArity ``Free.Rel 4 then return some (e.appFn!.appArg!, e.appArg!, "≈")
    return none

  /-- The drawing of an equation between closed terms, if `e` is one. -/
  def equation? (e : Expr) : MetaM (Option Html) := do
    let some (t, u, symbol) ← sides? e | return none
    let (some t, some u) := (← term? t, ← term? u) | return none
    return some (← render [t, u] symbol)

  /-- Draw the main goal when it relates two closed terms. -/
  @[server_rpc_method]
  def rpc (props : PanelWidgetProps) : RequestM (RequestTask Html) :=
    RequestM.asTask do
      let some g := props.goals[0]? | return .text "No goals."
      let html ← g.ctx.val.runMetaM {} do g.mvarId.withContext do equation? (← g.mvarId.getType)
      return html.getD (.text "The goal does not relate two closed terms of `Free`.")

  /-- Draw `t` or `t ≈ u` when the goal is a term or a relation between terms. -/
  @[expr_presenter]
  def drawPresenter : ExprPresenter where
    userName := "DisCoPy diagram"
    layoutKind := .block
    present e := do
      if let some t ← term? e then return ← render [t]
      if let some html ← equation? (← inferType e) then return html
      if let some html ← equation? e then return html
      throwError "not a closed term of `Free`"

  /-- `#draw t` draws a closed term of `Free S`, `#draw t, u` the equation
  between two. -/
  syntax (name := drawCmd) "#draw " term,+ : command

  open Elab Command in
  @[command_elab drawCmd]
  def elabDraw : CommandElab := fun
    | stx@`(#draw $ts,*) => do
      let html ← liftTermElabM do
        let terms ← ts.getElems.toList.mapM fun t => do
          let e ← Term.elabTermAndSynthesize t none
          let some json ← term? e | throwErrorAt t "not a closed term of `Free`: {e}"
          return json
        html <$> svg terms
      liftCoreM <| Widget.savePanelWidgetInfo (hash HtmlDisplayPanel.javascript)
        (return json% { html: $(← rpcEncode html) }) stx
    | _ => throwUnsupportedSyntax

end Draw

open Draw in
/-- The infoview panel drawing the goal with DisCoPy, shown with
`show_panel_widgets [DrawPanel]` or `with_panel_widgets [DrawPanel]`. -/
@[widget_module]
def DrawPanel : Component PanelWidgetProps := mk_rpc_widget% Draw.rpc

end DisCoLean.Monoidal
