{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Std.WP and Mutex proof bridges for IO and StateRef verification";
}
