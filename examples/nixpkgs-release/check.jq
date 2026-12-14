def outputs:
  .latest.builds | sort_by(.selection.name) | map({selection, derivationPath, reportedPath});

if map(.name) == ["earlier", "later"] and
   all(.[];
     .project == "nixpkgs" and .source == $sources[.name] and .latest.source == .source and
     (.latest.id | type == "number") and
     .latest.status == "succeeded" and .latest.evaluation.status == "succeeded" and
     (outputs | map(.selection)) == $selections and
     all(.latest.builds[]; .status == "succeeded" and
       (.reportedPath | startswith("/nix/store/")) and (.derivationPath | endswith(".drv")))) and
   .[0].latest.id != .[1].latest.id and (.[0] | outputs) == (.[1] | outputs)
then .[] | "\(.name) run \(.latest.id) succeeded with \(.latest.builds | length) matching outputs"
else error("Expected two successful Nixpkgs runs with matching selected outputs")
end
