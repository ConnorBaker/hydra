import HydraDocs.Publishing.Exchanges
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

private abbrev Sources := Std.HashMap String String

-- A source link alone is insufficient. Handwritten math can link to any line.
private partial def checkInline (sources : Sources) (title : String)
    (item : Verso.Doc.Inline Manual) : IO Unit := do
  match item with
  | .link #[.other node #[]] href =>
    if node.name == ``Informal.Math.Inline.bpMath then
      let .ok name := node.data.getObjValAs? String "leanDeclaration"
        | throw <| IO.userError s!"Handwritten math in {title}"
      unless sources.get? name == some href do
        throw <| IO.userError s!"Formula in {title} disagrees with Blueprint source for {name} at {href}"
  | .other node xs =>
    if node.name == ``Informal.Math.Inline.bpMath then
      throw <| IO.userError s!"Unlinked math in {title}"
    xs.forM (checkInline sources title)
  | .math _ _ => throw <| IO.userError s!"Handwritten math in {title}"
  | .emph xs | .bold xs | .link xs _ | .footnote _ xs | .concat xs =>
    xs.forM (checkInline sources title)
  | .text _ | .code _ | .image .. | .linebreak _ => pure ()

private partial def checkBlock (sources : Sources) (title : String)
    (block : Verso.Doc.Block Manual) : IO Unit := do
  match block with
  | .para xs => xs.forM (checkInline sources title)
  | .ul items | .ol _ items =>
    for item in items do item.contents.forM (checkBlock sources title)
  | .dl items =>
    for item in items do
      item.term.forM (checkInline sources title)
      item.desc.forM (checkBlock sources title)
  | .blockquote xs | .concat xs | .other _ xs => xs.forM (checkBlock sources title)
  | .code _ => pure ()

private partial def checkFormulas (sources : Sources) (part : Verso.Doc.Part Manual) : IO Unit := do
  part.title.forM (checkInline sources part.titleString)
  part.content.forM (checkBlock sources part.titleString)
  part.subParts.forM (checkFormulas sources)

private def writeSources (doc : Verso.Doc.Part Manual)
    (manifest : PreviewManifest.File) (site : System.FilePath) : IO Unit := do
  HydraDocs.Publishing.Exchanges.check manifest
  let workspace ← IO.FS.realPath "."
  let packages := (workspace / "packages").components
  let srcPath ← getSrcSearchPath
  let external := (workspace / ".lake" / "packages").components
  let mut sources : Sources := {}
  let mut pages : Std.HashMap Name (System.FilePath × Nat) := {}
  for preview in manifest.previews do
    for declaration in (preview.codeData.map (·.externalDecls)).getD #[] do
      let some href := declaration.sourceHref? | do
        match declaration.provenance with
        | .inWorkspace .. =>
          throw <| IO.userError s!"Missing source link for {declaration.canonical}"
        | .outWorkspace owner _ =>
          if owner.getRoot.toString.startsWith "Hydra" then
            throw <| IO.userError s!"Missing source for {owner}. Check LEAN_SRC_PATH."
        | .unknown =>
          if (`Hydra).isPrefixOf declaration.canonical then
            throw <| IO.userError s!"Missing source owner for {declaration.canonical}"
        continue
      unless href.startsWith linkRoot do
        throw <| IO.userError s!"Declaration {declaration.canonical} has an unmanaged source link"
      if let some previous := sources.get? declaration.canonical.toString then
        unless previous == href do
          throw <| IO.userError s!"Conflicting source links for {declaration.canonical}"
      sources := sources.insert declaration.canonical.toString href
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
      let lineCount ← match pages.get? moduleName with
        | some (previous, count) =>
          unless previous == source do
            throw <| IO.userError s!"Conflicting source files for module {moduleName}"
          pure count
        | none =>
          if moduleName.getRoot.toString.startsWith "Hydra" then
            -- Lake supplies the package leaf, regardless of the grouping directories above it.
            let some dir ← srcPath.findRootWithExt "lean" moduleName
              | throw <| IO.userError s!"Missing source root for {moduleName}"
            let root ← IO.FS.realPath dir
            unless packages.isPrefixOf root.components && (← (root / "lakefile.toml").pathExists) &&
                source == modToFilePath root moduleName "lean" do
              throw <| IO.userError s!"Source path {source} disagrees with module {moduleName}"
          else
            let inExternal := external.isPrefixOf source.components || (← do
              let some dir ← srcPath.findRootWithExt "lean" moduleName | pure false
              let root ← IO.FS.realPath dir
              pure (source == modToFilePath root moduleName "lean"))
            unless source.extension == some "lean" && inExternal do
              throw <| IO.userError s!"Source for {declaration.canonical} is outside the Lean source roots"
          let lines := ((← IO.FS.readFile source).splitOn "\n").toArray
          let output := site / page
          if let some parent := output.parent then
            IO.FS.createDirAll parent
          IO.FS.writeFile output (pageHtml moduleName lines)
          pages := pages.insert moduleName (source, lines.size)
          pure lines.size
      unless 0 < range.pos.line && range.pos.line ≤ range.endPos.line && range.endPos.line ≤ lineCount do
        throw <| IO.userError s!"Source range is outside the file for {declaration.canonical}"

  checkFormulas sources doc

/-- Publish exact source used by the manual for the declaration links that Blueprint emitted. -/
def publish : PreviewManifest.BlueprintExtraStep := fun prepared => do
  if let some files := prepared.previewFiles? then
    let output := match prepared.mode with
      | .single => "html-single"
      | .multi => "html-multi"
    liftM <| writeSources prepared.text files.manifest (prepared.config.destination / output)

end HydraDocs.Publishing.SourcePages
