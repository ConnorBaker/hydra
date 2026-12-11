import VersoBlueprint.PreviewManifest

namespace HydraDocs.Publishing.SourcePages

open Lean Informal Verso Genre Manual

private def linkRoot := "-verso-data/source/"

private def pageHtml (moduleName : Name) (lines : Array String) : String :=
  let title := moduleName.toString
  let rows := lines.zipIdx.map fun (line, index) =>
    let anchor := s!"L{index + 1}"
    Html.element "span" #[("id", anchor)] (.seq #[
      .element "a" #[("href", s!"#{anchor}")] (.text (toString (index + 1))),
      .text s!" {line}\n"
    ])
  let html := Html.element "html" #[("lang", "en")] (.seq #[
    .element "head" #[] (.seq #[
      .element "meta" #[("charset", "utf-8")] .empty,
      .element "title" #[] (.text title),
      .element "style" #[] (.text "span:target{background:#fe9;color:#111}")
    ]),
    .element "body" #[] (.seq #[
      .element "h1" #[] (.text title),
      .element "pre" #[] (.seq rows)
    ])
  ])
  "<!doctype html>\n" ++ html.render

private def sourceOwner (declaration : Data.ExternalRef) : IO (Name × System.FilePath) := do
  match declaration.provenance with
  | .inWorkspace moduleName path => pure (moduleName, path)
  | .outWorkspace moduleName (some path) => pure (moduleName, path)
  | _ => throw <| IO.userError s!"Source for {declaration.canonical} is outside the packaged workspace"

private def writeSources (manifest : PreviewManifest.File) (site : System.FilePath) : IO Unit := do
  let workspace ← IO.FS.realPath "."
  let sourceRoots := #[workspace / "lean", workspace / ".lake" / "packages"]
  let mut pages : Std.HashMap Name (System.FilePath × Nat) := {}
  for preview in manifest.previews do
    for declaration in (preview.codeData.map (·.externalDecls)).getD #[] do
      let some href := declaration.sourceHref? | continue
      unless href.startsWith linkRoot do
        throw <| IO.userError s!"Declaration {declaration.canonical} has an unmanaged source link"
      let (moduleName, sourcePath) ← sourceOwner declaration
      let moduleLabel := moduleName.toString
      unless (moduleLabel.splitOn ".").all
        (fun component => !component.isEmpty && component.all (fun c => c.isAlphanum || c == '_')) do
        throw <| IO.userError s!"Invalid published source module name {moduleName}"
      let some range := declaration.range?
        | throw <| IO.userError s!"Declaration {declaration.canonical} has no source range"
      let page := s!"{linkRoot}{moduleLabel}.html"
      unless href == s!"{page}#L{range.pos.line}" do
        throw <| IO.userError s!"Source link disagrees with range for {declaration.canonical}"
      let source ← IO.FS.realPath sourcePath
      unless source.extension == some "lean" &&
          sourceRoots.any (fun root => root.components.isPrefixOf source.components) do
        throw <| IO.userError s!"Source for {declaration.canonical} is outside the Lean source roots"
      let lineCount ← match pages.get? moduleName with
        | some (previous, count) =>
          unless previous == source do
            throw <| IO.userError s!"Conflicting source files for module {moduleName}"
          pure count
        | none =>
          let lines := ((← IO.FS.readFile source).splitOn "\n").toArray
          let output := site / page
          if let some parent := output.parent then
            IO.FS.createDirAll parent
          IO.FS.writeFile output (pageHtml moduleName lines)
          pages := pages.insert moduleName (source, lines.size)
          pure lines.size
      unless 0 < range.pos.line && range.pos.line ≤ range.endPos.line && range.endPos.line ≤ lineCount do
        throw <| IO.userError s!"Source range is outside the file for {declaration.canonical}"

/-- Publish exact source used by the manual for the declaration links that Blueprint emitted. -/
def publish : PreviewManifest.BlueprintExtraStep := fun prepared => do
  if let some files := prepared.previewFiles? then
    let output := match prepared.mode with
      | .single => "html-single"
      | .multi => "html-multi"
    liftM <| writeSources files.manifest (prepared.config.destination / output)

end HydraDocs.Publishing.SourcePages
