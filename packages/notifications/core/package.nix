{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Notification delivery, subscriber inboxes and recovery";
}
